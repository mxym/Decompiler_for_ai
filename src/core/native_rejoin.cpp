#include "native_function.hpp"
#include <algorithm>
#include <array>
#include <memory_resource>
#include <unordered_map>

namespace dfa::native {
namespace {
using Row=BodyRow;
using Kind=BodyRowKind;
using Form=RegionForm;
using Index=std::size_t;
constexpr Index none=SIZE_MAX;

// Transfer annotations are attached to the source RVA. A call already
// folded into a guard has no independent row, so keep that guard intact.
bool annotated(const FunctionCode &code,const Row &r) {
    if (code.transfers.empty()) return false;
    if (code.transfers.contains(r.rva)) return true;
    if (!r.op || !r.op->inline_guard) return false;
    // guarded_span proved exactly one action before the join.
    if (!r.op->direct) return true;
    const auto join=code.ops.find(*r.op->direct);
    return join==code.ops.end() || join==code.ops.begin() || code.transfers.contains(std::prev(join)->first);
}

// A display block starts at an exposed label and continues through any
// existing balanced statements. A nested label pins its block in place.
// A removed jump consumes its physical edges, including short-circuit
// branches. Unaccounted entries (calls, hidden edges) keep the label live.
struct Line {
    Index id;
    // The source indentation is a byte and a merged test has at most
    // seven edges. Carry both counts alongside the resolved block id.
    unsigned depth : 16;
    unsigned edges : 8 = 0;
    unsigned count_only : 1 = 0;
    std::uint32_t dest=UINT32_MAX;
};
struct Block {
    explicit Block(std::pmr::memory_resource *mr) : lines(mr) {}
    std::pmr::vector<Line> lines;
    Index label=none,prev=none,next=none;
    unsigned incoming=0;
    unsigned external=0;
    bool pinned=false,removed=false,dispatch=false;
};
struct Edge {
    Index to=none;
    bool jump=false;
};

class Joins {
    const Image &image;
    const FunctionCode &code;
    FunctionBody &body;
    // Label records and short display blocks live for this pass. Keep
    // the larger, repeatedly merged graph nodes independently reclaimable.
    std::array<std::byte,4096> scratch;
    std::pmr::monotonic_buffer_resource storage{scratch.data(),scratch.size()};
    std::vector<Block> blocks;
    std::pmr::unordered_map<std::uint32_t,std::uint32_t> labels{&storage};
    Index budget;
    bool changed=false;

    const Row &row(Index id) const { return body.compact_at(id); }
    const Row &at(const Line &l) const { return row(l.id); }
    Index add(Row r) {
        const auto id=body.rows.size()+body.alternatives.size();
        body.alternatives.push_back(std::move(r));
        return id;
    }
    Line literal(std::uint32_t ip,unsigned depth,std::string text) {
        return {add({.rva=ip,.kind=Kind::Text,.indented=static_cast<std::uint8_t>(depth),
                     .op=nullptr,.text=std::move(text)}),depth};
    }
    Line condition(Line l,Form form) {
        auto r=at(l);
        r.structure(form);
        r.text.clear();
        // A structured condition no longer jumps to its old label.
        return {add(std::move(r)),l.depth};
    }
    // A line may move through several nested arms before the order
    // settles. Keep the provisional depth on Line and copy a row only
    // when publishing that order, leaving the source view untouched.
    static void indent(Line &l,unsigned amount=1) { l.depth+=amount; }
    Index materialize(const Line &l) {
        if (at(l).indented==l.depth) return l.id;
        auto r=at(l);
        r.indented=static_cast<std::uint8_t>(l.depth);
        return add(std::move(r));
    }
    static bool label(const Row &r) {
        return r.kind==Kind::Text && r.text.starts_with('L') && r.text.ends_with(':');
    }
    static bool opens(const Row &r) {
        if (r.kind==Kind::Text) return r.text=="do {" || r.text=="while (true) {";
        if (!r.conditional() || r.has_action()) return false;
        return r.region==Form::If || r.region==Form::Taken || r.region==Form::While ||
               r.region==Form::WhileTaken || (r.op->guard && !r.op->inline_guard && r.region==Form::None);
    }
    static bool closes(const Row &r) {
        return r.kind==Kind::Text ? r.text=="}" : r.conditional() && (r.op->loop_latch || r.region==Form::Latch);
    }
    // Locate exposed labels first. This gives each block its initial
    // length and lets us resolve forward and backward edges just once.
    bool split(Index size) {
        const auto estimate=size/5+2;
        blocks.reserve(estimate);
        labels.reserve(estimate);
        blocks.emplace_back(&storage);
        Index begin=0;
        const auto id_at=[&](Index i) {return body.compact_rows.empty() ? i : body.compact_rows[i];};
        for (Index i=0;i<size;++i) {
            const auto id=id_at(i);
            const auto &r=row(id);
            if (!label(r) || r.indented) continue;
            const auto it=code.ops.find(r.rva);
            if (it==code.ops.end() || !it->second.incoming) return false;
            if (i) {
                blocks.back().lines.reserve(i-begin);
                blocks.back().next=blocks.size();
                blocks.emplace_back(&storage);
                blocks.back().prev=blocks.size()-2;
            }
            begin=i+1;
            auto &b=blocks.back();
            b.label=id;
            b.incoming=it->second.incoming;
            b.external=it->second.non_branch_entry;
            if (blocks.size()>UINT32_MAX || !labels.emplace(r.rva,static_cast<std::uint32_t>(blocks.size()-1)).second)
                return false;
        }
        blocks.back().lines.reserve(size-begin);

        // Physical aliases count independently even if the display only
        // mentions a destination once. A hidden target may already have
        // been structured elsewhere. It cannot be relabelled here.
        for (const auto &[ip,table]:code.switches) {
            bool complete=true;
            table.each_transfer([&](auto target,unsigned count) {
                const auto it=labels.find(target);
                if (it==labels.end()) { complete=false; return; }
                auto &b=blocks[it->second];
                if (b.external>b.incoming || count>b.incoming-b.external) { complete=false; return; }
                b.external+=count;
                b.pinned=b.dispatch=true;
            });
            if (!complete) return false;
        }

        // An else closes one arm and opens the other at the parent's depth.
        // Otherwise a jump in the first arm could capture the second arm.
        unsigned depth=0;
        Index block=0;
        for (Index i=0;i<size;++i) {
            const auto id=id_at(i);
            const auto &r=row(id);
            const bool pivot=r.region==Form::ElseIf || (r.kind==Kind::Text && r.text=="} else {");
            if (pivot || closes(r)) {
                if (!depth) return false;
                --depth;
            }
            if (depth!=r.indented) return false;
            if (label(r)) {
                if (depth) blocks[block].pinned=true;
                else {
                    if (i) ++block;
                    continue;
                }
            }
            if (annotated(code,r)) blocks[block].pinned=true;
            if (r.kind==Kind::SwitchPage || code.intersects_dispatch(r.rva,
                std::uint64_t(r.rva)+(r.op ? r.op->ins.length : 1)))
                blocks[block].pinned=blocks[block].dispatch=true;
            blocks[block].lines.push_back(resolve(id,depth,r));
            if (pivot || opens(r)) ++depth;
        }
        return !depth;
    }
    bool stops(const Block &b) const {
        if (b.lines.empty() || b.lines.back().depth) return false;
        const auto &r=at(b.lines.back());
        if (!r.op || r.conditional()) return false;
        return r.compact_exit() || r.op->no_return || r.op->ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR ||
               (r.kind==Kind::Text && r.text.starts_with("goto L")) ||
               terminal_instruction(r.op->ins,image.pe.subsystem);
    }
    Index target(const Line &l) const {
        return l.dest==UINT32_MAX || l.count_only || blocks[l.dest].removed ? none : l.dest;
    }
    // A jump already inside an inline action still contributes incoming
    // edges but cannot be moved independently of its enclosing condition.
    Line resolve(Index id,unsigned depth,const Row &r) const {
        Line l{id,depth};
        const bool action=r.has_action();
        const auto &edge=action ? row(r.inline_action-1) : r;
        if (!edge.op || !edge.op->destination || !edge.op->direct || edge.region!=Form::None ||
            edge.compact_exit() || edge.op->guard || edge.op->loop_latch) return l;
        const auto it=labels.find(*edge.op->direct);
        if (it==labels.end()) return l;
        l.dest=it->second;
        const auto kind=edge.op->ins.meta.category;
        if (kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR) l.edges=edge.op->branch_edges();
        l.count_only=action || r.compact_count!=1 ||
                     !(r.conditional() || (r.kind==Kind::Statement && r.op->ins.mnemonic==ZYDIS_MNEMONIC_JMP));
        return l;
    }
    Edge exit(const Block &b) const {
        if (!stops(b)) return {b.next,false};
        const auto to=target(b.lines.back());
        return {to,to!=none};
    }
    bool detached(const Block &b,unsigned edges) const {
        return b.prev!=none && b.incoming==edges && !b.pinned && stops(blocks[b.prev]);
    }
    void unlink(Index id) {
        auto &b=blocks[id];
        blocks[b.prev].next=b.next;
        if (b.next!=none) blocks[b.next].prev=b.prev;
        b.removed=true;
        changed=true;
    }
    static bool fits(std::span<const Line> lines) {
        return std::none_of(lines.begin(),lines.end(),[](const auto &l){return l.depth>=4;});
    }

    // Join only at the same continuation. If the test skips a suffix,
    // that suffix is the fall-through arm. A detached arm additionally
    // needs one exact owner and no fall-through from its physical neighbor.
    bool reduce(Index id,Edge out) {
        auto &b=blocks[id];
        if (out.to==none || b.pinned || b.lines.empty()) return false;
        const auto end=b.lines.size()-out.jump;
        for (auto k=end;k-- && end-k<=96;) {
            const auto head=b.lines[k];
            if (head.depth) continue;
            const auto to=target(head);
            if (to==none || to==id || !at(head).conditional()) continue;
            const auto edges=at(head).op->branch_edges();
            auto &side=blocks[to];
            if (side.incoming<edges) continue;
            const auto near=std::span(b.lines).subspan(k+1,end-k-1);
            if (to==out.to) {
                if (near.empty() || !fits(near)) continue;
                // Do not wrap an existing early return in another block.
                if (near.size()==1 && (at(near.front()).compact_exit() || at(near.front()).conditional())) continue;
                const auto ip=row(side.label).rva;
                b.lines[k]=condition(head,Form::If);
                for (auto &l:near) indent(l);
                b.lines.insert(b.lines.begin()+end,literal(ip,0,"}"));
                side.incoming-=edges;
                return true;
            }
            if (!detached(side,edges)) continue;
            const auto tail=exit(side);
            if (tail.to!=out.to) continue;
            const auto far=std::span(side.lines).first(side.lines.size()-tail.jump);
            if (far.empty() || near.size()+far.size()>96 || !fits(near) || !fits(far)) continue;
            // The original bridge out of the source stays in place.
            if (tail.jump && !blocks[tail.to].incoming) continue;
            const auto ip=tail.jump ? at(side.lines.back()).rva : row(blocks[tail.to].label).rva;
            b.lines[k]=condition(head,near.empty() ? Form::Taken : Form::If);
            for (auto &l:near) indent(l);
            for (auto &l:far) indent(l);
            Line bridge{};
            if (out.jump) { bridge=b.lines.back(); b.lines.pop_back(); }
            if (!near.empty()) b.lines.push_back(literal(row(side.label).rva,0,"} else {"));
            b.lines.insert(b.lines.end(),far.begin(),far.end());
            b.lines.push_back(literal(ip,0,"}"));
            if (out.jump) b.lines.push_back(bridge);
            if (tail.jump) --blocks[tail.to].incoming;
            unlink(to);
            return true;
        }
        return false;
    }

    // A nested skip can be scoped inside its existing if. The enclosing
    // statement must finish at the join: never cross an else or a latch.
    bool nested_skip(Index id,Edge out) {
        auto &b=blocks[id];
        if (b.pinned || out.to==none || b.lines.size()<4) return false;
        const auto end=b.lines.size()-out.jump-1;
        if (b.lines[end].depth || at(b.lines[end]).text!="}") return false;
        Index test=none,start=end;
        for (;start && end-start<=64 && b.lines[start-1].depth;--start) {
            const auto &line=b.lines[start-1];
            if (test==none && line.depth==1 && at(line).conditional() && target(line)==out.to)
                test=start-1;
        }
        if (!start || b.lines[start-1].depth || test==none || test+1==end) return false;
        const auto &open=at(b.lines[start-1]);
        if (!open.conditional() || !opens(open) ||
            (open.region!=Form::None && open.region!=Form::If && open.region!=Form::Taken)) return false;
        const auto tail=std::span(b.lines).subspan(test+1,end-test-1);
        const auto edges=at(b.lines[test]).op->branch_edges();
        auto &join=blocks[out.to];
        if (join.incoming<edges || !fits(tail) || (tail.size()==1 && at(tail.front()).conditional())) return false;
        b.lines[test]=condition(b.lines[test],Form::If);
        for (auto &l:tail) indent(l);
        b.lines.insert(b.lines.begin()+end,literal(row(join.label).rva,1,"}"));
        join.incoming-=edges;
        return true;
    }

    // A previous region may have enclosed the jumping arm before the
    // detached continuation was recognized. Convert the last jump of
    // that arm to an else only when the suffix reaches the very same join.
    bool close_arm(Index id,Edge out) {
        auto &b=blocks[id];
        if (b.pinned || out.to==none || !blocks[out.to].incoming) return false;
        const auto end=b.lines.size()-out.jump;
        for (auto i=end;i>2 && end-i<64;--i) {
            const auto &close=b.lines[i-1];
            const auto bridge=b.lines[i-2];
            if (close.depth || bridge.depth!=1 || target(bridge)!=out.to ||
                at(bridge).conditional() || at(close).text!="}") continue;
            auto start=i-2;
            while (start && b.lines[start-1].depth) --start;
            if (!start || start==i-2) continue;
            const auto &head=at(b.lines[start-1]);
            if (!head.conditional() || !opens(head) ||
                (head.region!=Form::If && head.region!=Form::Taken && head.region!=Form::None)) continue;
            if (i==end) {
                b.lines.erase(b.lines.begin()+i-2);
            } else {
                auto suffix=std::span(b.lines).subspan(i,end-i);
                if (!fits(suffix)) continue;
                const auto ip=at(bridge).rva;
                for (auto &line:suffix) indent(line);
                b.lines[i-2]=literal(ip,0,"} else {");
                std::rotate(b.lines.begin()+i-1,b.lines.begin()+i,b.lines.begin()+end);
                b.lines[end-1]=literal(row(blocks[out.to].label).rva,0,"}");
            }
            --blocks[out.to].incoming;
            return true;
        }
        return false;
    }

    // A jump, return or other terminal after an inverted guard becomes
    // its single action. Keep the complete row, including its target.
    bool invert(Index id,Edge out) {
        auto &b=blocks[id];
        if (b.dispatch || b.next==none || blocks[b.next].dispatch ||
            b.lines.size()<2 || b.lines.back().id>=UINT32_MAX ||
            annotated(code,at(b.lines.back()))) return false;
        if (!out.jump && (!stops(b) || at(b.lines.back()).op->non_branch_entry ||
            blocks[b.next].lines.size()!=1 || !stops(blocks[b.next]))) return false;
        auto &test=b.lines[b.lines.size()-2];
        if (test.depth || !at(test).conditional() || target(test)!=b.next) return false;
        const auto edges=at(test).op->branch_edges();
        if (blocks[b.next].incoming<edges) return false;
        test=condition(test,Form::If);
        body.compact_at(test.id).inline_action=static_cast<std::uint32_t>(b.lines.back().id+1);
        test=resolve(test.id,test.depth,at(test));
        b.lines.pop_back();
        blocks[b.next].incoming-=edges;
        return true;
    }

    // After folding a detached arm, an explicit jump may have become
    // fall-through or the next label may have lost its final predecessor.
    bool join_next(Index id,Edge out) {
        auto &b=blocks[id];
        if (b.dispatch || b.next==none || blocks[b.next].dispatch) return false;
        auto &next=blocks[b.next];
        bool drop=false;
        if (out.to!=b.next) return false;
        if (out.jump) {
            if (!next.incoming) return false;
            --next.incoming;
            b.lines.pop_back();
            drop=true;
        }
        if (next.incoming || next.lines.size()>192) return drop;
        b.lines.insert(b.lines.end(),next.lines.begin(),next.lines.end());
        b.pinned|=next.pinned;
        unlink(b.next);
        return true;
    }

    // Reusing a loop test is valid only for the same pure operation on
    // the same physical operands. Comparing formatted text would also
    // match loads, aliases or conditions derived from different flags.
    bool same_test(const Row &a,const Row &b,bool inverse) const {
        if (a.kind!=Kind::Condition || b.kind!=Kind::Condition || a.op->comparisons!=1 ||
            a.op->pair!=FunctionOp::Single || b.op->pair!=FunctionOp::Single) return false;
        const auto branch=a.op->ins.mnemonic;
        if (inverse) {
            if (!((branch==ZYDIS_MNEMONIC_JNZ && b.op->ins.mnemonic==ZYDIS_MNEMONIC_JZ) ||
                  (branch==ZYDIS_MNEMONIC_JZ && b.op->ins.mnemonic==ZYDIS_MNEMONIC_JNZ))) return false;
        } else if (branch!=b.op->ins.mnemonic) return false;
        const auto &x=code.ops.at(a.rva);
        if (b.op->tests_result) {
            // A register update followed by JZ/JNZ already tests its
            // written value. Keep the update itself inside the loop.
            if ((branch!=ZYDIS_MNEMONIC_JZ && branch!=ZYDIS_MNEMONIC_JNZ) ||
                x.ins.mnemonic!=ZYDIS_MNEMONIC_TEST || x.names || x.object_inputs[0] || x.object_inputs[1] ||
                x.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || x.ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                x.ops[0].reg.value!=x.ops[1].reg.value) return false;
            const auto j=code.ops.find(b.rva);
            if (j==code.ops.begin() || j==code.ops.end() || j->second.incoming) return false;
            const auto &[ip,op]=*std::prev(j);
            return ip+op.ins.length==b.rva && result_sets_zero_sign(op.ins,op.ops) &&
                   op.ops[0].reg.value==x.ops[0].reg.value;
        }
        if (b.op->comparisons!=1) return false;
        const auto &y=code.ops.at(b.rva);
        if (x.ins.mnemonic!=y.ins.mnemonic || x.names || y.names || x.object_inputs!=y.object_inputs ||
            (x.ins.mnemonic!=ZYDIS_MNEMONIC_TEST && x.ins.mnemonic!=ZYDIS_MNEMONIC_CMP)) return false;
        for (unsigned i=0;i<2;++i) {
            const auto &p=x.ops[i],&q=y.ops[i];
            if (p.type!=q.type || p.size!=q.size) return false;
            if (p.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                if (p.reg.value!=q.reg.value) return false;
            } else if (p.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || p.imm.value.u!=q.imm.value.u) return false;
        }
        return true;
    }

    // Before rotation the first test jumps over the update or bypasses
    // the loop. Account for every back edge before using it as a while.
    Index initial_test(Index id,Index side,unsigned used,bool test) const {
        const auto &b=blocks[id];
        if (b.next==none || b.prev==none || b.incoming!=used+1) return none;
        const auto gate=b.prev==side ? blocks[side].prev : b.prev;
        if (gate==none || !exit(blocks[gate]).jump || exit(blocks[gate]).to!=b.next) return none;
        const auto &prefix=blocks[gate].lines;
        if (prefix.size()<2) return none;
        const auto &first=prefix[prefix.size()-2];
        if (first.depth || !at(first).conditional() || target(first)!=id ||
            (test && !same_test(at(first),at(b.lines.back()),false))) return none;
        if (side!=none) {
            const auto &s=blocks[side];
            const auto &last=s.lines[s.lines.size()-exit(s).jump-1];
            if (last.depth || target(last)!=b.next || !same_test(at(first),at(last),true)) return none;
        }
        return gate;
    }

    // A common rotated loop has two latches. One path jumps to the
    // update before the header, the other repeats from the header itself.
    // Place the update on its own path. Never repeat the initial gate or
    // let a continue bypass a required update.
    bool loop(Index id) {
        auto &b=blocks[id];
        if (!b.incoming || b.pinned || b.lines.size()<2 || b.lines.size()>96) return false;
        const auto latch=b.lines.back();
        if (latch.depth) return false;
        const auto dest=target(latch);
        if (dest==none) return false;
        const bool test=at(latch).conditional();
        Index side=none,arm=none;
        unsigned used=0;
        if (dest==id) used=at(latch).op->branch_edges();
        else if (!test) side=dest;
        else return false;
        if (side==none) {
            for (Index j=0;j+1<b.lines.size();++j) {
                const auto &l=b.lines[j];
                if (l.depth || !at(l).conditional()) continue;
                const auto to=target(l);
                if (to!=none && to!=id && detached(blocks[to],at(l).op->branch_edges()) &&
                    exit(blocks[to]).to==id) {
                    arm=j; side=to;
                    break;
                }
            }
        }
        if (side!=none) {
            const auto &s=blocks[side];
            const auto edge=exit(s);
            if (edge.to!=id || (arm==none && !detached(s,1)) ||
                s.lines.size()<=Index(edge.jump) || s.lines.size()+b.lines.size()>96) return false;
            if (edge.jump) ++used;
            for (const auto &l:s.lines) if (l.depth+unsigned(arm!=none)>=4) return false;
        }
        // A second entry at the header keeps its original label. The body
        // has no other labels, and an update block is exclusively owned.
        if (b.incoming<used) return false;
        if (side==none && !test) return false;
        const auto leave=b.next;
        if (!fits(b.lines)) return false;
        auto gate=initial_test(id,side,used,test);
        if (gate!=none && blocks[leave].incoming<1u+unsigned(side!=none)) gate=none;
        std::pmr::vector<Line> output(&storage);
        output.reserve(b.lines.size()+4+(side==none ? 0 : blocks[side].lines.size()));
        if (gate==none) output.push_back(literal(row(b.label).rva,0,"while (true) {"));
        else {
            auto &prefix=blocks[gate].lines;
            output.push_back(condition(prefix[prefix.size()-2],Form::WhileTaken));
            prefix.resize(prefix.size()-2);
            --b.incoming;
            blocks[leave].incoming-=1u+unsigned(side!=none);
        }
        auto emit=[&](Line line,bool nested) {
            if (!line.depth && at(line).conditional()) {
                const auto to=target(line);
                const auto count=at(line).op->branch_edges();
                if (to!=none && (to==leave || to==id) && blocks[to].incoming>=count) {
                    blocks[to].incoming-=count;
                    line=condition(line,to==leave ? Form::BreakIf : Form::ContinueIf);
                }
            }
            indent(line,1u+nested);
            output.push_back(line);
        };
        auto update=[&](bool nested) {
            const auto &s=blocks[side];
            const auto count=s.lines.size()-exit(s).jump-(gate!=none);
            for (Index j=0;j<count;++j) emit(s.lines[j],nested);
            return at(s.lines.back()).rva;
        };
        b.incoming-=used;
        for (Index j=0;j+1<b.lines.size();++j) {
            if (j!=arm) emit(b.lines[j],false);
            else {
                auto enter=condition(b.lines[j],Form::Taken);
                indent(enter);
                output.push_back(enter);
                const auto ip=update(true);
                output.push_back(literal(ip,2,"continue"));
                output.push_back(literal(ip,1,"}"));
            }
        }
        auto close=at(latch).rva;
        if (side!=none && arm==none) close=update(false);
        if (test && gate==none) {
            auto final=condition(latch,Form::BreakUnless);
            indent(final);
            output.push_back(final);
        }
        output.push_back(literal(close,0,"}"));
        if (side!=none) unlink(side);
        b.lines=std::move(output);
        return true;
    }

    // Split the remaining layout at exposed decisions, including implicit
    // fall-through edges. An edge with no transfer row is mandatory in the
    // final order. No new jumps to inferred addresses are manufactured.
    struct Link {
        Index to=none,via=none;
    };
    struct Node {
        std::vector<Line> lines;
        Link next,taken;
        Index label=none;
        unsigned entries=0,unclaimed=0;
        bool interior=false,removed=false,keep=false;
        bool plain() const { return taken.to==none; }
        bool unique() const { return entries==1 && !interior && !removed; }
    };
    std::vector<Node> nodes;
    static constexpr unsigned max_depth=5;
    static constexpr Index max_arm=240;

    // Earlier structured guards may still be counted on a physical
    // destination. Recount only at the end of layout, never in code.ops.
    // A direct call into the body, unlike a structured test, is an entry.
    void entries() {
        for (auto &b:blocks) b.incoming=b.external;
        for (const auto &b:blocks) {
            if (b.removed) continue;
            for (const auto &l:b.lines) if (l.edges) blocks[l.dest].incoming+=l.edges;
        }
    }

    // An if arm ending immediately before a common continuation can
    // reach that continuation just by closing its braces. Walk complete
    // scopes backwards, treating each else as a separate arm. A loop
    // close never implies fall-through, even when its indentation fits.
    bool finish(Block &b,Index lo,Index end,unsigned level,Index dest,Index &fuel) {
        auto &lines=b.lines;
        auto &join=blocks[dest];
        if (level>max_depth || lo>=end || !join.incoming) return false;
        for (auto j=end;j>lo && fuel;) {
            const auto l=lines[--j];
            --fuel;
            if (l.depth!=level) continue;
            const auto &r=at(l);
            if (r.kind==Kind::Text && r.text=="}" && j+1==end) {
                // Find the opener before visiting either arm. Closing a
                // while with a break has different semantics from an if.
                auto i=j;
                Index pivot=none;
                while (i>lo && fuel) {
                    --fuel;
                    const auto &prev=lines[--i];
                    if (prev.depth>level) continue;
                    if (prev.depth!=level || at(prev).region==Form::ElseIf) break;
                    if (at(prev).text=="} else {") { pivot=i; continue; }
                    const auto &test=at(prev);
                    if (opens(test) && test.conditional() &&
                        test.region!=Form::While && test.region!=Form::WhileTaken) {
                        if (pivot!=none && finish(b,pivot+1,j,level+1,dest,fuel)) return true;
                        if (finish(b,i+1,pivot==none ? j : pivot,level+1,dest,fuel)) return true;
                    }
                    break;
                }
            }
            if (target(l)!=dest) continue;
            const auto edges=r.op->branch_edges();
            if (join.incoming<edges) continue;
            if (!r.conditional()) {
                if (!level || j+1!=end || j==lo) continue;
                lines.erase(lines.begin()+j);
            } else {
                if (j+1==end || end-j>112 || level>=max_depth) continue;
                auto tail=std::span(lines).subspan(j+1,end-j-1);
                if (tail.size()==1 && at(tail.front()).conditional()) continue;
                if (std::any_of(tail.begin(),tail.end(),[](Line x){return x.depth>=max_depth;})) continue;
                lines[j]=condition(l,Form::If);
                for (auto &inner:tail) indent(inner);
                lines.insert(lines.begin()+end,literal(row(join.label).rva,level,"}"));
            }
            join.incoming-=edges;
            return true;
        }
        return false;
    }
    void endings(Index size) {
        Index fuel=size*12;
        for (auto i=blocks.size();i-- && fuel;) {
            auto &b=blocks[i];
            if (b.removed || b.pinned) continue;
            for (unsigned pass=0;pass<8 && fuel;++pass) {
                const auto edge=exit(b);
                if (edge.to==none || edge.to==i || !blocks[edge.to].incoming ||
                    !finish(b,0,b.lines.size()-edge.jump,0,edge.to,fuel)) break;
                changed=true;
            }
        }
    }

    // Move a whole one-entry interval, including local labels, under
    // its sole test. Secondary exits remain explicit. The first block
    // has no implicit predecessor and the last one cannot fall through.
    // A label inside must have every incoming edge in this interval.
    bool island(Index id,Index &fuel) {
        auto &b=blocks[id];
        if (b.removed || b.dispatch) return false;
        for (Index k=0;k<b.lines.size() && fuel;++k) {
            --fuel;
            const auto test=b.lines[k];
            const auto first=target(test);
            if (first==none || first==id || test.depth>=max_depth) continue;
            const auto &r=at(test);
            const bool branch=r.conditional();
            const auto &side=blocks[first];
            if (!detached(side,r.op->branch_edges()) || (!branch && !test.depth) ||
                (!test.depth && stops(side))) continue;
            const auto depth=test.depth+unsigned(branch);
            // Unlink only removes blocks, so this interval stays in
            // ascending block order even across successive reductions.
            constexpr Index max_pieces=16;
            std::array<Index,max_pieces> members;
            Index count=0;
            for (auto j=first;j!=none && j!=id && count<max_pieces;j=blocks[j].next)
                members[count++]=j;
            const auto candidates=std::span(members).first(count);
            std::array<unsigned,max_pieces> incoming{};
            incoming[0]=r.op->branch_edges();
            Index take=0,total=0,used=0;
            for (auto j:candidates) {
                const auto &part=blocks[j];
                if (part.pinned || part.lines.size()+1>=fuel || part.lines.size()+total>128) break;
                fuel-=part.lines.size()+1;
                if (std::any_of(part.lines.begin(),part.lines.end(),
                                [&](Line l){return l.depth+depth>max_depth;})) break;
                total+=part.lines.size()+1;
                ++used;
                // Count each block once, including edges into later members.
                // Check only the prefix through the current terminal block.
                for (const auto &l:part.lines) {
                    const auto to=target(l);
                    if (to<first || to>candidates.back()) continue;
                    const auto pos=std::lower_bound(candidates.begin(),candidates.end(),to);
                    if (pos!=candidates.end() && *pos==to) incoming[pos-candidates.begin()]+=at(l).op->branch_edges();
                }
                if (!stops(part) || part.lines.empty()) continue;
                bool exact=true;
                for (Index n=0;n<used;++n)
                    if (incoming[n]!=blocks[members[n]].incoming) { exact=false; break; }
                if (exact) { take=j; break; }
            }
            if (!take) continue;
            const auto pieces=candidates.first(used);
            const auto &end=blocks[take].lines.back();
            const auto ip=at(end).rva;
            // The normal reducer handles adjacent top-level diamonds.
            if (!test.depth && pieces.size()==1) continue;
            if (branch && pieces.size()==1 && side.lines.size()==1 && target(end)!=none) continue;
            std::vector<Line> arm;
            arm.reserve(total+2);
            if (branch) arm.push_back(condition(test,Form::Taken));
            for (auto j:pieces) {
                if (j!=first && blocks[j].incoming) arm.push_back({blocks[j].label,depth});
                for (auto l:blocks[j].lines) {
                    indent(l,depth);
                    arm.push_back(l);
                }
                unlink(j);
            }
            b.pinned|=pieces.size()>1;
            if (branch) arm.push_back(literal(ip,test.depth,"}"));
            b.lines.erase(b.lines.begin()+k);
            b.lines.insert(b.lines.begin()+k,arm.begin(),arm.end());
            return true;
        }
        return false;
    }

    bool graph() {
        std::vector<Index> first(blocks.size(),none);
        nodes.reserve(blocks.size()*2);
        for (Index i=0;i<blocks.size();++i) {
            const auto &b=blocks[i];
            if (b.removed) continue;
            first[i]=nodes.size();
            auto &root=nodes.emplace_back();
            root.label=b.label;
            root.unclaimed=b.incoming;
            root.interior=b.pinned;
            Index start=0;
            for (Index j=0;j<b.lines.size();++j) {
                const auto &line=b.lines[j];
                if (line.depth || b.pinned) continue;
                const auto to=target(line);
                if (to==none || !at(line).conditional()) continue;
                auto &n=nodes.back();
                n.lines.assign(b.lines.begin()+start,b.lines.begin()+j);
                n.taken={to,line.id};
                n.next={nodes.size(),none};
                nodes.emplace_back();
                start=j+1;
            }
            auto &tail=nodes.back();
            const auto out=exit(b);
            tail.lines.assign(b.lines.begin()+start,b.lines.end()-out.jump);
            if (out.jump) tail.next={out.to,b.lines.back().id};
            else if (out.to!=none) tail.next={nodes.size(),none};
            else if (!stops(b)) return false;
        }
        // Leading entry, calls, jumps in opaque nested statements and
        // references not represented by a graph arc all keep their owner.
        ++nodes.front().entries;
        for (auto &n:nodes) {
            for (auto *edge:{&n.next,&n.taken}) {
                if (edge->to==none) continue;
                if (edge->via!=none) {
                    edge->to=first[edge->to];
                    if (edge->to==none) return false;
                    auto &left=nodes[edge->to].unclaimed;
                    const auto count=row(edge->via).op->branch_edges();
                    if (left<count) return false;
                    left-=count;
                }
                ++nodes[edge->to].entries;
            }
        }
        for (auto &n:nodes) if (n.unclaimed) {
            n.keep=true;
            ++n.entries;
        }
        return true;
    }

    static bool room(const Node &n) {
        return n.lines.size()<=max_arm &&
               std::none_of(n.lines.begin(),n.lines.end(),[](Line l){return l.depth>=max_depth;});
    }
    static void append_nested(Node &dst,Node &src) {
        const auto start=dst.lines.size();
        dst.lines.insert(dst.lines.end(),src.lines.begin(),src.lines.end());
        for (auto &l:std::span(dst.lines).subspan(start)) ++l.depth;
        src.removed=true;
    }
    std::uint32_t anchor(const Node &n) const {
        if (n.next.via!=none) return row(n.next.via).rva;
        if (n.next.to!=none && nodes[n.next.to].label!=none) return row(nodes[n.next.to].label).rva;
        return at(n.lines.back()).rva;
    }
    bool sequence(Index id) {
        auto &n=nodes[id];
        if (n.next.to==none || n.next.to==id) return false;
        auto &tail=nodes[n.next.to];
        if (!tail.unique() || tail.lines.size()>512) return false;
        if (!n.plain() && (!tail.plain() || !tail.lines.empty() || tail.next.to==none)) return false;
        // A unique successor is consumed here. Reuse the longer
        // buffer so a chain does not retain a copy of each suffix.
        if (n.lines.size()<tail.lines.size()) {
            tail.lines.insert(tail.lines.begin(),n.lines.begin(),n.lines.end());
            n.lines.swap(tail.lines);
        } else n.lines.insert(n.lines.end(),tail.lines.begin(),tail.lines.end());
        tail.removed=true;
        n.next=tail.next;
        if (n.plain()) n.taken=tail.taken;
        return true;
    }

    // For a diamond, consume only the private arms. Either edge into
    // the common continuation can be a fall-through. Prefer that edge
    // so the original mandatory fall-through chain remains contiguous.
    bool diamond(Index id) {
        auto &n=nodes[id];
        if (n.plain() || n.next.to==none || n.next.to==n.taken.to ||
            n.next.to==id || n.taken.to==id) return false;
        auto &a=nodes[n.taken.to],&b=nodes[n.next.to];
        const bool left=a.unique() && a.plain() && room(a);
        const bool right=b.unique() && b.plain() && room(b);
        if (!left && !right) return false;
        const auto test=Line{n.taken.via,0};
        const bool two=left && right && !a.lines.empty() && !b.lines.empty() &&
                       a.next.to==b.next.to && a.next.to!=none;
        if (two) {
            n.lines.push_back(condition(test,Form::If));
            append_nested(n,b);
            n.lines.push_back(literal(anchor(b),0,"} else {"));
            append_nested(n,a);
            n.lines.push_back(literal(anchor(a),0,"}"));
            n.next=b.next.via==none ? b.next : a.next;
            --nodes[n.next.to].entries;
        } else {
            const bool x=left && !a.lines.empty() && (a.next.to==n.next.to ||
                         (a.next.to==none && a.lines.size()<=24));
            const bool y=right && !b.lines.empty() && (b.next.to==n.taken.to ||
                         (b.next.to==none && b.lines.size()<=24));
            if (!x && !y) return false;
            const bool take=x && (!y || a.lines.size()<=b.lines.size());
            auto &side=take ? a : b;
            const auto other=take ? n.next : n.taken;
            // When the fall arm returns, the taken path has to follow
            // the closing brace. A conditional cannot stand in for JMP.
            n.lines.push_back(condition(test,take ? Form::Taken : Form::If));
            append_nested(n,side);
            n.lines.push_back(literal(anchor(side),0,"}"));
            if (side.next.to!=none) --nodes[other.to].entries;
            if (!take) n.next=side.next.to==none ? other : side.next;
            else if (side.next.to!=none && side.next.via==none) n.next=side.next;
        }
        n.taken={};
        return true;
    }
    // The header may be preceded by an entry jump from a distant block.
    // Consume a back edge only after all other entries into its body have
    // disappeared. The header itself may still be shared by other paths.
    bool cycle(Index id) {
        auto &n=nodes[id];
        if (n.label==none || n.plain() || n.interior || n.next.to==none || n.next.to==n.taken.to || !room(n)) return false;
        const auto test=Line{n.taken.via,0};
        const auto ip=at(test).rva;
        const bool self=n.taken.to==id || n.next.to==id;
        auto repeats=[&](Index dest) {
            const auto &side=nodes[dest];
            return side.unique() && side.plain() && side.next.to==id && room(side);
        };
        const bool take=self ? n.taken.to==id : repeats(n.taken.to);
        if (!self && !take && !repeats(n.next.to)) return false;
        if (self && n.lines.empty()) return false;
        auto &side=nodes[take ? n.taken.to : n.next.to];
        if (!self && side.lines.empty()) return false;
        const auto start=row(n.label).rva;
        if (self && take) {
            for (auto &l:n.lines) ++l.depth;
            n.lines.insert(n.lines.begin(),literal(start,0,"do {"));
            n.lines.push_back(condition(test,Form::Latch));
        } else {
            if (n.lines.empty()) {
                n.lines.push_back(condition(test,take ? Form::WhileTaken : Form::While));
            } else {
                for (auto &l:n.lines) ++l.depth;
                n.lines.insert(n.lines.begin(),literal(start,0,"while (true) {"));
                n.lines.push_back(condition({test.id,1},take ? Form::BreakUnless : Form::BreakIf));
            }
            if (!self) append_nested(n,side);
            n.lines.push_back(literal(self ? ip : anchor(side),0,"}"));
        }
        if (!take) n.next=n.taken;
        n.taken={};
        --n.entries;
        return true;
    }

    Line bridge(Index via,unsigned depth) {
        const auto &r=row(via);
        // A conditional whose other arm now exits has become the
        // unconditional transfer at the end of the surviving path.
        if (r.conditional()) {
            const auto *source=r.op;
            auto line=literal(r.rva,depth,"goto L"+hex_rva(*source->direct));
            body.compact_at(line.id).op=source;
            return line;
        }
        return {via,depth};
    }

    // Bring a private out-of-line arm back to its test even if it ends
    // at another shared continuation. Its outgoing jump remains visible.
    bool attach(Index id) {
        auto &n=nodes[id];
        if (n.plain() || n.taken.to==id || n.next.to==id) return false;
        auto &a=nodes[n.taken.to];
        if (!a.unique() || !a.plain() || !room(a) || a.lines.empty() ||
            a.next.via==none || a.next.to==id || a.next.to==n.next.to ||
            nodes[a.next.to].entries<2 || a.lines.size()>64) return false;
        n.lines.push_back(condition({n.taken.via,0},Form::Taken));
        append_nested(n,a);
        n.lines.push_back(bridge(a.next.via,1));
        n.lines.push_back(literal(anchor(a),0,"}"));
        nodes[a.next.to].keep=true;
        n.taken={};
        return true;
    }

    // An irreducible or shared side exit can stay explicit. Keep its
    // destination anchored, then resume reducing the fall-through arm.
    bool side_exit(Index id) {
        auto &n=nodes[id];
        if (n.plain() || n.next.to==none || n.next.to==id || n.taken.to==id ||
            n.taken.to==n.next.to) return false;
        auto &a=nodes[n.taken.to],&b=nodes[n.next.to];
        if (a.entries<2 || (!n.unique() && (!b.unique() || b.lines.size()>512))) return false;
        n.lines.push_back({n.taken.via,0});
        a.keep=true;
        n.taken={};
        // Both successors may be shared. Keeping the branch in its
        // original position can still expose a diamond in our parent.
        sequence(id);
        return true;
    }

    // Linearize the reduced graph without ever manufacturing a jump.
    // Reserve adjacency for all implicit edges first. Reject conflicting
    // requirements and cycles. A residual branch always has its original
    // destination row. Commit the new order only when it saves transfers.
    bool layout(Index before) {
        std::vector<Index> pred(nodes.size(),none),order;
        order.reserve(nodes.size());
        for (Index i=0;i<nodes.size();++i) {
            const auto &n=nodes[i];
            if (n.removed) continue;
            if (!n.plain()) nodes[n.taken.to].keep=true;
            const auto edge=n.next;
            if (edge.to==none || edge.via!=none) continue;
            if (!edge.to || pred[edge.to]!=none || nodes[edge.to].removed) return false;
            pred[edge.to]=i;
        }
        // Follow explicit bridges as well, provided they do not split
        // a required chain or move an earlier entry in front of the root.
        std::vector<bool> placed(nodes.size());
        Index live=0;
        for (Index i=0;i<nodes.size();++i) {
            if (nodes[i].removed) continue;
            ++live;
            if (pred[i]!=none || placed[i]) continue;
            for (auto j=i;j!=none;) {
                if (placed[j] || nodes[j].removed) return false;
                placed[j]=true;
                order.push_back(j);
                const auto edge=nodes[j].next;
                if (edge.via!=none && (placed[edge.to] || pred[edge.to]!=none)) break;
                j=edge.to;
            }
        }
        if (order.size()!=live) return false;
        Index after=0;
        for (Index k=0;k<order.size();++k) {
            auto &n=nodes[order[k]];
            const auto next=k+1<order.size() ? order[k+1] : none;
            if (!n.plain()) {
                n.lines.push_back({n.taken.via,0});
                ++after;
            }
            if (n.next.to!=none && n.next.to!=next) {
                if (n.next.via==none || nodes[n.next.to].removed) return false;
                nodes[n.next.to].keep=true;
                n.lines.push_back(bridge(n.next.via,0));
                ++after;
            }
        }
        if (after>=before) return false;
        for (auto j:order) if (nodes[j].keep && nodes[j].label==none) return false;
        auto &out=body.compact_rows;
        out.clear();
        for (auto j:order) {
            const auto &n=nodes[j];
            if (n.keep) out.push_back(n.label);
            for (const auto &l:n.lines) out.push_back(materialize(l));
        }
        return true;
    }
    // Form a natural loop by walking predecessors from a back edge to
    // its header. Every interior entry must come from this set. An extra
    // predecessor from an opaque statement, a call or the entry is fatal.
    struct Arc { Index from,prev; };
    bool ring(Index head,Index last,const std::vector<Index> &parents,
              const std::vector<Arc> &arcs,std::vector<Index> &local,Index &fuel) {
        if (nodes[head].label==none) return false;
        std::vector<Index> names{head,last};
        local[head]=0;
        local[last]=1;
        struct Reset {
            std::vector<Index> &map,&keys;
            ~Reset() { for (auto i:keys) map[i]=none; }
        } reset{local,names};
        Index length=0;
        for (Index k=0;k<names.size();++k) {
            const auto i=names[k];
            const auto &n=nodes[i];
            const auto cost=n.lines.size()+1;
            if (cost>=fuel) { fuel=0; return false; }
            fuel-=cost;
            length+=cost;
            if (n.interior || n.removed || names.size()>96 || length>512 || !room(n)) return false;
            if (!k) continue;
            unsigned incoming=0;
            for (Index p=parents[i];p!=none;p=arcs[p].prev) {
                const auto v=arcs[p].from;
                ++incoming;
                if (local[v]!=none) continue;
                if (!v || names.size()>=96) return false;
                local[v]=names.size();
                names.push_back(v);
            }
            if (incoming!=n.entries) return false;
        }

        // The only implicit exit must remain the fall-through after the
        // loop. Otherwise choose the most common exit. Keep secondary
        // exits as their exact, original jumps.
        Link leave;
        unsigned backs=0,exits=0;
        std::vector<std::pair<Link,unsigned>> outside;
        for (auto i:names) {
            const auto &n=nodes[i];
            for (auto edge:{n.next,n.taken}) {
                if (edge.to==none) continue;
                if (edge.to==head) ++backs;
                if (local[edge.to]!=none) continue;
                if (edge.via==none) {
                    if (leave.to!=none && leave.to!=edge.to) return false;
                    leave=edge;
                }
                auto it=std::find_if(outside.begin(),outside.end(),
                                     [&](auto &item){return item.first.to==edge.to;});
                if (it==outside.end()) outside.emplace_back(edge,1u);
                else ++it->second;
            }
        }
        if (outside.empty() || nodes[head].entries<=backs) return false;
        const bool required=leave.to!=none;
        for (auto [edge,count]:outside) {
            if (required ? edge.to!=leave.to : count<=exits) continue;
            if (!required) leave=edge;
            exits=count;
        }
        if (!exits) return false;

        // Work on a small unpublished graph. Only a complete reduction
        // is a proof that no transfer can enter the middle of this loop.
        const auto base=nodes.size();
        const auto saved=body.alternatives.size();
        nodes.reserve(base+names.size());
        for (auto i:names) {
            Node copy=nodes[i];
            copy.entries=0;
            nodes.push_back(std::move(copy));
        }
        auto internal=[&](Link edge) {
            return edge.to!=none && edge.to!=head && local[edge.to]!=none;
        };
        auto action=[&](Link edge,std::uint32_t ip) -> Line {
            if (edge.to==head) return literal(ip,0,"continue");
            if (edge.to==leave.to) return literal(ip,0,"break");
            return bridge(edge.via,0);
        };
        for (auto i=base;i<nodes.size();++i) {
            auto &n=nodes[i];
            if (!n.plain() && (!internal(n.taken) || !internal(n.next))) {
                const bool take=!internal(n.taken);
                const auto edge=take ? n.taken : n.next;
                const auto test=Line{n.taken.via,0};
                if (edge.to==leave.to || (take && edge.to==head)) {
                    const auto form=edge.to==head ? Form::ContinueIf : take ? Form::BreakIf : Form::BreakUnless;
                    n.lines.push_back(condition(test,form));
                } else if (take) {
                    n.lines.push_back(test);
                } else {
                    const auto ip=at(test).rva;
                    const auto value=action(edge,ip);
                    const auto guard=condition(test,Form::If);
                    body.compact_at(guard.id).inline_action=static_cast<std::uint32_t>(value.id+1);
                    n.lines.push_back(guard);
                }
                if (!take) n.next=n.taken;
                n.taken={};
            }
            if (n.next.to!=none && !internal(n.next)) {
                const auto ip=n.next.via==none ? anchor(n) : row(n.next.via).rva;
                n.lines.push_back(action(n.next,ip));
                n.next={};
            }
            for (auto *edge:{&n.next,&n.taken}) {
                if (edge->to==none) continue;
                edge->to=base+local[edge->to];
                ++nodes[edge->to].entries;
            }
        }
        const auto unfinished=[&] {
            return std::any_of(nodes.begin()+base+1,nodes.end(),[](const Node &n){return !n.removed;});
        };
        for (unsigned pass=0;pass<12 && unfinished();++pass) {
            bool progress=false;
            for (auto i=nodes.size();i-->base;) {
                if (!nodes[i].removed && (sequence(i) || diamond(i))) progress=true;
            }
            if (!progress) break;
        }
        auto &first=nodes[base];
        if (unfinished() || !first.plain() || first.next.to!=none || first.removed ||
            !room(first) || first.lines.empty()) {
            nodes.resize(base);
            body.alternatives.resize(saved);
            return false;
        }
        auto &header=nodes[head];
        const auto ip=header.label!=none ? row(header.label).rva : at(first.lines.front()).rva;
        auto &last_line=first.lines.back();
        const auto end=at(last_line).rva;
        if (!last_line.depth && at(last_line).kind==Kind::Text && at(last_line).text=="continue")
            first.lines.pop_back();
        header.lines.clear();
        header.lines.push_back(literal(ip,0,"while (true) {"));
        append_nested(header,first);
        header.lines.push_back(literal(end,0,"}"));
        header.taken={};
        header.next=leave;
        header.entries-=backs;
        nodes.resize(base);
        nodes[leave.to].entries-=exits-1;
        for (auto [edge,count]:outside) if (edge.to!=leave.to) nodes[edge.to].keep=true;
        for (Index k=1;k<names.size();++k) nodes[names[k]].removed=true;
        return true;
    }

    bool loops(Index &fuel) {
        bool backwards=false;
        for (Index i=1;i<nodes.size();++i) {
            const auto &n=nodes[i];
            if (!n.removed && (n.next.to<i || n.taken.to<i)) { backwards=true; break; }
        }
        if (!backwards) return false;
        std::vector<Index> parents(nodes.size(),none),local(nodes.size(),none);
        std::vector<Arc> arcs;
        arcs.reserve(nodes.size()*2);
        for (Index i=0;i<nodes.size();++i) {
            const auto &n=nodes[i];
            if (n.removed) continue;
            for (auto edge:{n.next,n.taken}) if (edge.to!=none) {
                arcs.push_back({i,parents[edge.to]});
                parents[edge.to]=arcs.size()-1;
            }
        }
        // DFS is iterative so deeply branched inputs do not consume the
        // process stack. Rebuild predecessor lists only after a reduction.
        std::vector<unsigned char> seen(nodes.size());
        std::vector<Index> path;
        path.reserve(nodes.size());
        for (Index i=0;i<nodes.size() && fuel;++i) {
            if (nodes[i].removed || seen[i]) continue;
            path.push_back(i);
            while (!path.empty() && fuel) {
                const auto v=path.back();
                if (seen[v]==2) {
                    seen[v]=3;
                    path.pop_back();
                    continue;
                }
                const auto next=seen[v]++ ? nodes[v].taken.to : nodes[v].next.to;
                if (next==none || next==v || seen[next]==3) continue;
                if (!seen[next]) path.push_back(next);
                else if (ring(next,v,parents,arcs,local,fuel)) return true;
            }
        }
        return false;
    }

    bool chains(Index size) {
        unsigned exposed=0;
        for (const auto &b:blocks) {
            if (b.removed) continue;
            if (!b.pinned) for (auto l:b.lines) {
                if (!l.depth && target(l)!=none && at(l).conditional() && ++exposed>=2) break;
            }
            if (exposed>=2 || (exit(b).jump && ++exposed>=2)) break;
        }
        if (exposed<2) return false;
        if (!graph()) return false;
        Index before=0;
        for (const auto &n:nodes) before+=!n.plain()+(n.next.via!=none);
        if (before<2) return false;
        Index fuel=size*24,loop_fuel=size*10;
        for (unsigned round=0;round<16 && fuel;++round) {
            bool progress=false;
            for (auto i=nodes.size();i-- && fuel;) {
                auto &n=nodes[i];
                if (n.removed) continue;
                const auto cost=1+n.lines.size();
                fuel-=std::min(fuel,cost);
                if (sequence(i) || diamond(i) || cycle(i)) progress=true;
            }
            if (progress || (code.back_edge && loop_fuel && loops(loop_fuel))) continue;
            for (auto i=nodes.size();i--;) {
                if (nodes[i].removed || !attach(i)) continue;
                --before;
                progress=true;
            }
            if (progress) continue;
            for (auto i=nodes.size();i--;) {
                if (nodes[i].removed || !side_exit(i)) continue;
                --before;
                progress=true;
            }
            if (!progress) break;
        }
        return layout(before);
    }

public:
    Joins(const Image &im,const FunctionCode &fn,FunctionBody &view)
        : image(im),code(fn),body(view),budget(0) {}

    void run(Index size,bool cleanup=false) {
        if (!split(size)) return;
        if (cleanup) entries();
        // A bounded number of sweeps over the live blocks also handles
        // nested arms in reverse layout. A missed reduction costs a goto.
        budget=12*size;
        for (unsigned round=0;round<8 && budget;++round) {
            bool progress=false;
            for (Index i=blocks.size();i-- && budget;) {
                auto &b=blocks[i];
                if (b.removed) continue;
                const auto cost=std::min<Index>(b.lines.size(),96)+1;
                budget-=std::min(cost,budget);
                // Failed rules leave the block and its successor intact.
                const auto out=exit(b);
                if (loop(i) || close_arm(i,out) || nested_skip(i,out) || reduce(i,out) ||
                    join_next(i,out) || invert(i,out)) progress=true;
            }
            if (!progress) break;
            changed=true;
        }
        if (blocks.size()>2) {
            if (!cleanup) entries();
            Index fuel=12*size;
            for (auto i=blocks.size();i-- && fuel;) {
                for (unsigned pass=0;pass<4 && fuel;++pass)
                    if (!island(i,fuel)) break;
            }
            endings(size);
            const auto saved=body.alternatives.size();
            if (!cleanup && code.switches.empty() && chains(size)) {
                // A moved arm can expose a new common suffix. Run the
                // local rules once on this order, without another graph.
                if (nodes.size()>=6) Joins(image,code,body).run(body.compact_rows.size(),true);
                return;
            }
            body.alternatives.resize(saved);
        }
        if (!changed) return;
        auto &order=body.compact_rows;
        order.clear();
        order.reserve(size);
        for (const auto &b:blocks) {
            if (b.removed) continue;
            if (b.label!=none && b.incoming) order.push_back(b.label);
            for (const auto &l:b.lines) order.push_back(materialize(l));
        }
    }
};

// Work on the chosen layout. Flattening a guard on just one candidate
// can change which loop or shared exit the graph planner would select.
struct Guards {
    const Image &image;
    const FunctionCode &code;
    FunctionBody &body;
    std::vector<Index> &order=body.compact_rows;
    const Index size=order.empty() ? body.rows.size() : order.size();

    Index id(Index i) const { return order.empty() ? i : order[i]; }
    const Row &at(Index i) const { return body.compact_at(id(i)); }
    void ensure_order() {
        if (!order.empty()) return;
        order.reserve(size);
        for (Index k=0;k<size;++k) order.push_back(k);
    }
    // Inline actions and the address-ordered view still use the old rows.
    Row &copy(Index i) {
        auto r=at(i);
        order[i]=body.rows.size()+body.alternatives.size();
        return body.alternatives.emplace_back(std::move(r));
    }
    bool pinned(const Row &r) const {
        return r.kind==Kind::SwitchPage || annotated(code,r) || code.jumps.contains(r.rva) ||
               r.compact_label || (r.op && r.op->non_branch_entry) ||
               (r.kind==Kind::Text && r.text.starts_with('L'));
    }
    static bool guard(const Row &r) {
        return r.op && r.conditional() && !r.has_action() && !r.compact_exit() && !r.op->inline_guard &&
               (r.region==Form::If || r.region==Form::Taken ||
                (r.region==Form::None && r.op->guard && !r.op->loop_latch));
    }
    bool stops(const Row &r) const {
        if (r.kind==Kind::Text)
            return r.text=="break" || r.text=="continue" || r.text=="ret" || r.text.starts_with("goto L");
        return r.op && !r.conditional() && (r.compact_exit() || r.kind==Kind::ReturnValue ||
            r.kind==Kind::FloatReturn || r.op->no_return || r.op->ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR ||
            terminal_instruction(r.op->ins,image.pe.subsystem));
    }

    // Both arms must end in unconditional transfers at their own depth.
    // The short suffix must also be straight-line. Neither arm may have
    // an alternate entry. Keep every action with its original predicate.
    void flatten() {
        for (Index i=4;i+1<size;++i) {
            const auto &close=at(i);
            if (close.kind!=Kind::Text || close.text!="}" || close.indented>=5 ||
                at(i-1).indented!=close.indented+1 || !stops(at(i-1))) continue;
            const auto level=close.indented;
            auto end=none;
            for (auto k=i+1;k<size && k<=i+3;++k) {
                const auto &r=at(k);
                if (r.indented!=level || pinned(r)) break;
                if (stops(r)) { end=k+1; break; }
                if (r.kind==Kind::Text || !r.op || r.conditional() ||
                    r.op->ins.meta.category==ZYDIS_CATEGORY_COND_BR) break;
            }
            if (end==none) continue;
            auto first=i;
            while (first && i-first<96 && at(first-1).indented>level && !pinned(at(first-1))) --first;
            if (!first) continue;
            const auto &head=at(first-1);
            if (head.indented!=level || !guard(head)) continue;
            // Prefer one-line checks and no-return calls. Otherwise
            // invert only when the main path is substantially longer.
            const auto width=end-i-1;
            const auto *exit=at(end-1).op;
            const bool single=width==1 && (head.op->comparisons==1 || (exit && exit->no_return));
            if (i-first<(single ? 3 : 4*width)) continue;
            const auto form=head.region==Form::Taken ? Form::If : Form::Taken;
            ensure_order();
            auto &gate=copy(first-1);
            gate.structure(form);
            gate.text.clear();
            const auto join=at(first).rva;
            copy(i).rva=join;
            for (Index k=first;k<i;++k) --copy(k).indented;
            for (Index k=i+1;k<end;++k) ++copy(k).indented;
            std::rotate(order.begin()+i,order.begin()+i+1,order.begin()+end);
            std::rotate(order.begin()+first,order.begin()+i,order.begin()+end);
            i=end-1;
        }
    }

    // Recognize both an existing conditional RET and the one-statement
    // block exposed by flatten(). A status write, a result expression or
    // a RET with stack adjustment must keep its own action.
    Index past_return(Index i) const {
        const auto &r=at(i);
        if (r.kind!=Kind::Condition || !r.op || pinned(r) || !r.op->comparisons || r.compact_count!=1 ||
            r.has_action() || r.result_bits || r.op->inline_guard || r.op->loop_latch || r.op->compare_back ||
            r.op->live_flags_after) return i;
        if (r.bare_exit) return i+1;
        if (i+2>=size || !guard(r)) return i;
        const auto &ret=at(i+1),&end=at(i+2);
        if (ret.kind!=Kind::Statement || !ret.op || pinned(ret) || ret.indented!=r.indented+1 ||
            ret.saved_input || ret.compact_count!=1 || ret.compact_exit() ||
            ret.op->ins.mnemonic!=ZYDIS_MNEMONIC_RET || ret.op->ins.raw.prefix_count ||
            ret.op->ins.operand_count_visible || ret.op->ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
            ret.op->ins.operand_width!=64 || end.kind!=Kind::Text || end.text!="}" ||
            end.indented!=r.indented) return i;
        return i+3;
    }
    std::string expr(Index i,const Row *input=nullptr) const {
        const auto &r=at(i);
        const bool taken=r.region==Form::Taken || (r.region==Form::None && !r.op->guard);
        return branch_expression(image,code,r,taken,input);
    }

    // OR preserves the order of the tests and stops at the first exit.
    // Use the same single-evaluation checks as the loop expression pass
    // for any load or call between two such tests.
    void combine() {
        Index kept=0;
        for (Index i=0;i<size;++i) {
            const auto end=past_return(i);
            if (end==i) {
                if (kept!=i) order[kept]=order[i];
                ++kept;
                continue;
            }
            std::string text;
            Row r{.rva=at(i).rva,.kind=Kind::Text,.saved_input=at(i).saved_input,
                  .indented=at(i).indented,.op=nullptr,.text={}};
            auto j=end;
            for (unsigned n=1;n<4 && j<size && at(j).indented==at(i).indented;++n) {
                const auto *input=at(j).conditional() ? nullptr : &at(j);
                if (input && (pinned(*input) || !input->op || input->compact_exit() ||
                              input->region!=Form::None)) break;
                const auto test=j+(input ? 1 : 0);
                if (test>=size || at(test).indented!=at(i).indented) break;
                const auto next=past_return(test);
                if (next==test) break;
                auto term=expr(test,input);
                if (term.empty()) break;
                if (text.empty()) text=expr(i);
                if (text.empty() || text.size()+4+term.size()>104) break;
                text+=" || "+term;
                r.saved_input|=at(test).saved_input || (input && input->saved_input);
                body.project_call(r,at(test).predicate_call(code,input),id(j),id(test));
                j=next;
            }
            if (j>end) {
                ensure_order();
                if (body.track_sources)
                    for (auto k=i;k<j;++k) body.include_source(r,id(k));
                r.text="if ("+text+") ret";
                order[kept]=body.rows.size()+body.alternatives.size();
                body.alternatives.push_back(std::move(r));
            } else {
                // A plain conditional return can still consume a call's
                // result during compact rendering.
                if (end==i+3) {
                    ensure_order();
                    auto &gate=copy(i);
                    gate.bare_exit=true;
                    body.include_source(gate,id(i+1));
                    gate.text.clear();
                }
                if (kept!=i) order[kept]=order[i];
            }
            ++kept;
            i=j-1;
        }
        if (kept<size) order.resize(kept);
    }
};

bool eligible(const Image &image,const FunctionCode &code) {
    return code.has_targets && !code.overlap && !code.fragment && !code.windowed && code.partial.empty() && !image.project;
}
} // namespace

void compact_joins(const Image &image,const FunctionCode &code,FunctionBody &body) {
    if (!eligible(image,code) || !code.jumps.empty() || !code.local_dispatch_closed()) return;
    const auto size=body.compact_rows.empty() ? body.rows.size() : body.compact_rows.size();
    if (size<4) return;
    const auto at=[&](Index i) -> const Row & {
        return body.compact_at(body.compact_rows.empty() ? i : body.compact_rows[i]);
    };
    unsigned transfers=0;
    for (Index i=0;i<size;++i) {
        const auto &r=at(i);
        if (!r.op || !r.op->destination || r.op->guard || r.op->loop_latch || r.compact_exit() ||
            r.has_action() || r.region!=Form::None ||
            (!r.conditional() && !(r.kind==Kind::Statement && r.op->ins.mnemonic==ZYDIS_MNEMONIC_JMP))) continue;
        // A short wrapper may have just one local edge, over a return
        // to its final tail call. invert() checks both terminal rows.
        if (++transfers==2 || (i+4==size && r.conditional() && at(i+2).kind==Kind::Text &&
            at(i+2).text.starts_with('L') && r.op->direct==at(i+2).rva)) {
            Joins(image,code,body).run(size);
            return;
        }
    }
}

void compact_guards(const Image &image,const FunctionCode &code,FunctionBody &body) {
    if (!eligible(image,code)) return;
    Guards view{image,code,body};
    view.flatten();
    view.combine();
}
} // namespace dfa::native
