#include "native_function.hpp"
#include <algorithm>
#include <unordered_map>

namespace dfa::native {
namespace {
using Row=BodyRow;
using Kind=BodyRowKind;
using Form=RegionForm;
using Index=std::size_t;
constexpr Index none=SIZE_MAX;

// A display block starts at an exposed label and continues through any
// existing balanced statements. A nested label pins its block in place.
// A removed jump consumes its physical edges, including short-circuit
// branches. Unaccounted entries (calls, hidden edges) keep the label live.
struct Line {
    Index id;
    unsigned depth;
};
struct Block {
    std::vector<Line> lines;
    Index label=none,prev=none,next=none;
    unsigned incoming=0;
    bool pinned=false,removed=false;
};
struct Edge {
    Index to=none;
    bool jump=false;
};

class Joins {
    const Image &image;
    const FunctionCode &code;
    FunctionBody &body;
    std::vector<Block> blocks;
    std::unordered_map<std::uint32_t,Index> labels;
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
        l.id=add(std::move(r));
        return l;
    }
    void indent(Line &l) {
        auto r=at(l);
        ++r.indented;
        l.id=add(std::move(r));
        ++l.depth;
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
    // An else closes one arm and opens the other at the parent's depth.
    // Otherwise a jump in the first arm could capture the second arm.
    bool split(Index size) {
        unsigned depth=0;
        blocks.emplace_back();
        for (Index i=0;i<size;++i) {
            const auto id=body.compact_rows.empty() ? i : body.compact_rows[i];
            const auto &r=row(id);
            const bool pivot=r.region==Form::ElseIf || (r.kind==Kind::Text && r.text=="} else {");
            if (pivot || closes(r)) {
                if (!depth) return false;
                --depth;
            }
            if (depth!=r.indented) return false;
            if (label(r)) {
                if (depth) blocks.back().pinned=true;
                else {
                    const auto it=code.ops.find(r.rva);
                    if (it==code.ops.end() || !it->second.incoming) return false;
                    if (i) {
                        blocks.back().next=blocks.size();
                        blocks.emplace_back();
                        blocks.back().prev=blocks.size()-2;
                    }
                    auto &b=blocks.back();
                    b.label=id;
                    b.incoming=it->second.incoming;
                    if (!labels.emplace(r.rva,blocks.size()-1).second) return false;
                    continue;
                }
            }
            blocks.back().lines.push_back({id,depth});
            if (pivot || opens(r)) ++depth;
        }
        return !depth;
    }
    bool stops(const Block &b) const {
        if (b.lines.empty() || b.lines.back().depth) return false;
        const auto &r=at(b.lines.back());
        if (!r.op || r.conditional()) return false;
        return r.compact_exit() || r.op->no_return || r.op->ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR ||
               terminal_instruction(r.op->ins,image.pe.subsystem);
    }
    Index target(const Line &l) const {
        const auto &r=at(l);
        if (!r.op || !r.op->destination || !r.op->direct || r.region!=Form::None || r.compact_exit() ||
            r.has_action() || r.op->guard || r.op->loop_latch || r.compact_count!=1 ||
            !(r.conditional() || (r.kind==Kind::Statement && r.op->ins.mnemonic==ZYDIS_MNEMONIC_JMP))) return none;
        const auto it=labels.find(*r.op->direct);
        return it==labels.end() || blocks[it->second].removed ? none : it->second;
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
    bool reduce(Index id) {
        auto &b=blocks[id];
        const auto out=exit(b);
        if (out.to==none || b.pinned || b.lines.empty()) return false;
        const auto end=b.lines.size()-out.jump;
        for (auto k=end;k-- && end-k<=96;) {
            const auto head=b.lines[k];
            if (head.depth || !at(head).conditional()) continue;
            const auto to=target(head);
            if (to==none || to==id) continue;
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
    bool nested_skip(Index id) {
        auto &b=blocks[id];
        const auto out=exit(b);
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
    bool close_arm(Index id) {
        auto &b=blocks[id];
        const auto out=exit(b);
        if (b.pinned || out.to==none || !blocks[out.to].incoming) return false;
        const auto end=b.lines.size()-out.jump;
        for (auto i=end;i>2 && end-i<64;--i) {
            const auto &close=b.lines[i-1];
            const auto bridge=b.lines[i-2];
            if (close.depth || at(close).text!="}" || bridge.depth!=1 ||
                at(bridge).conditional() || target(bridge)!=out.to) continue;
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

    // The jump after an inverted guard becomes its single action. Keep
    // that jump's target and count, including any shared destination.
    bool invert(Index id) {
        auto &b=blocks[id];
        if (b.next==none || b.lines.size()<2 || !exit(b).jump) return false;
        auto &test=b.lines[b.lines.size()-2];
        if (test.depth || !at(test).conditional() || target(test)!=b.next) return false;
        const auto edges=at(test).op->branch_edges();
        if (blocks[b.next].incoming<edges) return false;
        test=condition(test,Form::If);
        body.compact_at(test.id).inline_action=static_cast<std::uint32_t>(b.lines.back().id+1);
        b.lines.pop_back();
        blocks[b.next].incoming-=edges;
        return true;
    }

    // After folding a detached arm, an explicit jump may have become
    // fall-through or the next label may have lost its final predecessor.
    bool join_next(Index id) {
        auto &b=blocks[id];
        if (b.next==none) return false;
        auto &next=blocks[b.next];
        bool drop=false;
        const auto out=exit(b);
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
        if (!b.incoming || b.pinned || b.lines.size()<2 || b.lines.size()>96 || !fits(b.lines)) return false;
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
        auto gate=initial_test(id,side,used,test);
        if (gate!=none && blocks[leave].incoming<1u+unsigned(side!=none)) gate=none;
        std::vector<Line> output;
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
            indent(line);
            if (nested) indent(line);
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

public:
    Joins(const Image &im,const FunctionCode &fn,FunctionBody &view)
        : image(im),code(fn),body(view),budget(0) {}

    void run(Index size) {
        if (!split(size)) return;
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
                if (loop(i) || close_arm(i) || nested_skip(i) || reduce(i) || join_next(i) || invert(i))
                    progress=true;
            }
            if (!progress) break;
            changed=true;
        }
        if (!changed) return;
        auto &order=body.compact_rows;
        order.clear();
        order.reserve(size);
        for (const auto &b:blocks) {
            if (b.removed) continue;
            if (b.label!=none && b.incoming) order.push_back(b.label);
            for (auto l:b.lines) order.push_back(l.id);
        }
    }
};
} // namespace

void compact_joins(const Image &image,const FunctionCode &code,FunctionBody &body) {
    if (!code.has_targets || code.overlap || code.fragment || code.windowed || !code.partial.empty() ||
        !code.jumps.empty() || !code.switches.empty() || !code.transfers.empty() || image.project) return;
    const auto size=body.compact_rows.empty() ? body.rows.size() : body.compact_rows.size();
    if (size<5) return;
    unsigned transfers=0;
    for (Index i=0;i<size;++i) {
        const auto &r=body.compact_at(body.compact_rows.empty() ? i : body.compact_rows[i]);
        if (r.op && r.op->destination && !r.op->guard && !r.op->loop_latch && !r.compact_exit() &&
            !r.has_action() && r.region==Form::None &&
            (r.conditional() || (r.kind==Kind::Statement && r.op->ins.mnemonic==ZYDIS_MNEMONIC_JMP)) &&
            ++transfers==2) {
            Joins(image,code,body).run(size);
            break;
        }
    }
}
} // namespace dfa::native
