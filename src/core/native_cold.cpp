#include "native_function.hpp"
#include "native_decode.hpp"
#include "native_project.hpp"
#include <algorithm>

namespace dfa::native {
namespace {
using U32=std::uint32_t;
using Row=BodyRow;
using Kind=BodyRowKind;
using It=decltype(FunctionCode::ops)::const_iterator;

// A compiler can place an uncommon path after the normal return and
// jump back to the hot path. A contiguous address interval is not
// enough to prove that the cold path belongs to a single condition.
struct Layout {
    const Image &image;
    const FunctionCode &code;
    FunctionBody &body;
    std::size_t size;

    std::size_t original(std::size_t i) const {
        return body.compact_rows.empty() ? i : body.compact_rows[i];
    }
    const Row &row(std::size_t i) const { return body.compact_at(original(i)); }
    bool named(U32 ip) const {return image.project && !image.project->label(ip).empty();}
    std::size_t lower(U32 ip) const {
        std::size_t a=0,b=size;
        while (a<b) {
            const auto mid=a+(b-a)/2;
            if (row(mid).rva<ip) a=mid+1;
            else b=mid;
        }
        return a;
    }
    std::size_t label(U32 ip) const {
        const auto i=lower(ip);
        if (i==size || row(i).rva!=ip || row(i).kind!=Kind::Text ||
            !row(i).text.starts_with('L') || named(ip)) return size;
        return i;
    }
    bool stops(const FunctionOp &op) const {
        return op.no_return || op.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR ||
               terminal_instruction(op.ins,image.pe.subsystem);
    }
    // A forward guard may rejoin in the middle of the arm. Every
    // physical predecessor at that point must come from the prefix
    // already walked. Do not accept a backward edge or another entry.
    static bool local_join(It first,It target,unsigned &budget) {
        if (!target->second.incoming) return true;
        if (!budget) return false;
        --budget;
        unsigned edges=0;
        for (auto p=first;p!=target;++p) {
            const auto &op=p->second;
            if (op.ins.meta.category==ZYDIS_CATEGORY_COND_BR && op.destination==&target->second &&
                op.direct==target->first) ++edges;
        }
        return edges==target->second.incoming;
    }
    // The path can have side exits but no exterior entry. Check every
    // physical instruction, including restores hidden by the compact view.
    It last_op(It first) const {
        auto it=first;
        unsigned budget=8;
        for (unsigned n=0;n<64;++n) {
            const auto &[ip,op]=*it;
            if (named(ip) || (op.ins.meta.category==ZYDIS_CATEGORY_COND_BR &&
                              (!op.direct || !op.destination))) break;
            if (stops(op)) return it;
            ++it;
            if (it==code.ops.end() || it->first!=std::uint64_t(ip)+op.ins.length || !local_join(first,it,budget)) break;
        }
        return code.ops.end();
    }
    // Admit complete nested if blocks only. An unmatched close would
    // move code across the boundary of a different region. The caller
    // separately checks the machine edges and the maximum output depth.
    bool scope(std::size_t a,std::size_t b,unsigned base,unsigned limit,bool &flat) const {
        unsigned level=0;
        for (;a<b;++a) {
            const auto &r=row(a);
            if (r.kind==Kind::Text) {
                if (!level || r.text!="}") return false;
                --level;
            } else if (r.region!=RegionForm::None && r.region!=RegionForm::If) return false;
            if (r.indented!=base+level || (r.op && r.op->loop_latch)) return false;
            if (r.conditional() && (r.region==RegionForm::If || (r.op->guard && !r.op->inline_guard))) {
                if (++level>limit) return false;
                flat=false;
            }
        }
        return !level;
    }
    bool fallthrough(const Row &head,U32 join) const {
        auto it=code.ops.find(head.rva);
        for (unsigned j=0;j<head.branch_lookahead() && it!=code.ops.end() && &it->second!=head.op;++j) ++it;
        if (it==code.ops.end() || &it->second!=head.op) return false;
        std::uint64_t ip=std::uint64_t(it->first)+it->second.ins.length;
        const auto start=std::next(it);
        unsigned budget=8;
        for (unsigned n=0;ip<join && n<64;++n) {
            ++it;
            if (it==code.ops.end() || it->first!=ip || named(it->first) || stops(it->second)) return false;
            const auto &op=it->second;
            if ((n ? !local_join(start,it,budget) : op.incoming!=unsigned(head.op->pair==FunctionOp::Bypass)) ||
                (op.ins.meta.category==ZYDIS_CATEGORY_COND_BR && (!op.direct || !op.destination))) return false;
            ip+=it->second.ins.length;
        }
        return ip==join;
    }
};

struct Arm {
    std::size_t test,block,last,join;
    bool rejoins,flat;
};
std::optional<Arm> analyze(const Layout &view,std::size_t test,std::size_t enclosing_join=0) {
    const auto &head=view.row(test);
    if (!head.conditional() || head.region!=RegionForm::None || head.indented>=4 || head.compact_exit()) return {};
    const auto &op=*head.op;
    if (op.guard || op.loop_latch || !op.direct || *op.direct==head.rva || !op.destination ||
        op.destination->incoming!=op.branch_edges()) return {};
    const auto block=view.label(*op.direct);
    if (block==view.size || block==test+1 || view.row(block).indented) return {};
    const auto start=view.code.ops.find(*op.direct);
    if (start==view.code.ops.end() || start==view.code.ops.begin() ||
        !view.stops(std::prev(start)->second)) return {};
    const auto exit=view.last_op(start);
    if (exit==view.code.ops.end() ||
        view.code.intersects_dispatch(start->first,std::uint64_t(exit->first)+exit->second.ins.length) ||
        view.code.intersects_dispatch(head.rva,std::uint64_t(head.rva)+1)) return {};
    // Calls, a return or the final transfer must all stay in the view.
    // An elided jump to a physically adjacent block is a fall-through here.
    const auto &[ip,tail]=*exit;
    if (tail.folded || view.code.transfers.contains(ip)) return {};
    auto last=block;
    while (last+1<view.size && view.row(last+1).rva<=ip) ++last;
    bool flat=true;
    const auto limit=enclosing_join ? 0u : 3u-head.indented;
    if (last==block || (block<=test && test<=last) || !view.scope(block+1,last+1,0,limit,flat)) return {};
    const auto &final=view.row(last);
    if (enclosing_join) {
        // The suffix of either parent arm already ends at this join.
        // Moving the taken path is valid even if the join is behind it.
        if (tail.ins.mnemonic!=ZYDIS_MNEMONIC_JMP || final.op!=&tail || final.kind!=Kind::Statement ||
            final.compact_exit() || !tail.destination || tail.direct!=view.row(enclosing_join).rva ||
            last==block+1 || last-block>7) return {};
        return Arm{test,block,last,enclosing_join,true,flat};
    }
    if (tail.ins.mnemonic==ZYDIS_MNEMONIC_JMP) {
        const bool setup=final.kind==Kind::CallSetup && !tail.linked();
        if (final.op!=&tail || (!setup && final.kind!=Kind::Statement) || final.compact_exit()) return {};
        if (tail.destination && tail.direct && *tail.direct>head.rva &&
            last>block+1 && last-block<=18) {
            const auto join=view.label(*tail.direct);
            if (join<view.size && join>test && (join<block || block<test) &&
                !view.code.intersects_dispatch(head.rva,*tail.direct) &&
                join-test<=17 && view.row(join).indented==head.indented &&
                view.scope(test+1,join,head.indented,limit,flat) && view.fallthrough(head,*tail.direct))
                return Arm{test,block,last,join,true,flat};
        }
        // A grouped jump still contains the assignments on this arm.
        if (last==block+1 && !setup) return {};
    } else if (final.op!=&tail && !final.result_bits) return {};
    // Preserve the final transfer if the continuation is elsewhere.
    // Keep large cold paths outside the first page of the hot path.
    if (last-block>6) return {};
    return Arm{test,block,last,test+1,false,flat};
}

} // namespace

void compact_alternatives(const Image &image,const FunctionCode &code,FunctionBody &body) {
    if (!code.has_targets || code.overlap || code.fragment || !code.partial.empty() ||
        !code.jumps.empty() || !code.local_dispatch_closed() || (image.project && image.project->has_comments())) return;
    const Layout view{image,code,body,body.compact_rows.empty() ? body.rows.size() : body.compact_rows.size()};
    std::vector<Arm> arms;
    // A nested test may have its own detached target. Never remove that
    // target unless the corresponding test is also rewritten. Both the
    // test/fall-through and moved rows belong to exactly one replacement.
    std::vector<unsigned char> used;
    for (std::size_t i=0;i<view.size;++i) {
        if (!used.empty() && used[i]) continue;
        const auto arm=analyze(view,i);
        if (!arm) continue;
        if (used.empty()) used.resize(view.size);
        const auto &[test,block,last,join,rejoins,flat]=*arm;
        const auto busy=[&](std::size_t a,std::size_t b) {
            return std::any_of(used.begin()+a,used.begin()+b,[](auto x){return x!=0;});
        };
        if (busy(block,last+1) || busy(test,join) || (rejoins && used[join])) continue;
        std::fill(used.begin()+test,used.begin()+join,1);
        std::fill(used.begin()+block,used.begin()+last+1,2);
        if (rejoins && view.row(last).op->destination->incoming==1) used[join]=2;
        arms.push_back(*arm);
    }
    if (arms.empty()) return;
    // Within a verified alternative both the straight-line and detached
    // sides can contain further tests leading to the same continuation.
    // Claim disjoint blocks before emission so a backward target can be
    // removed safely. Keep detached work bounded on the first page.
    std::vector<Arm> nested;
    for (const auto &a:arms) {
        if (!a.rejoins || !a.flat || view.row(a.test).indented>=3) continue;
        unsigned removed=1,budget=12;
        auto collect=[&](std::size_t first,std::size_t end) {
            auto depth=1u+view.row(a.test).indented;
            for (auto j=first;j<end && budget && depth<4;++j) {
                auto sub=analyze(view,j,a.join);
                if (!sub || sub->last-sub->block>budget ||
                    std::any_of(used.begin()+sub->block,used.begin()+sub->last+1,[](auto x){return x!=0;})) continue;
                if (j!=first && !nested.empty() && nested.back().test+1==j) --depth;
                ++depth;
                std::fill(used.begin()+sub->block,used.begin()+sub->last+1,2);
                nested.push_back(*sub);
                budget-=static_cast<unsigned>(sub->last-sub->block);
                ++removed;
            }
        };
        collect(a.test+1,a.join);
        collect(a.block+1,a.last);
        if (!used[a.join] && view.row(a.last).op->destination->incoming==removed) used[a.join]=2;
    }
    auto &extra=body.alternatives;
    std::vector<std::size_t> order;
    order.reserve(view.size);
    auto append=[&](Row row) {
        order.push_back(body.rows.size()+extra.size());
        extra.push_back(std::move(row));
    };
    auto next=arms.begin();
    auto child=nested.begin();
    for (std::size_t i=0;i<view.size;++i) {
        if (used[i]==2) continue;
        if (next==arms.end() || next->test!=i) {
            order.push_back(view.original(i));
            continue;
        }
        const auto &a=*next++;
        auto head=view.row(i);
        const auto depth=head.indented;
        const bool two=a.join>i+1;
        head.structure(two ? RegionForm::If : RegionForm::Taken);
        append(std::move(head));
        auto indent=[&](std::size_t first,std::size_t after,unsigned base) {
            auto level=static_cast<std::uint8_t>(depth+1);
            bool chain=false;
            for (auto j=first;j<after;++j) {
                auto row=view.row(j);
                row.indented=static_cast<std::uint8_t>(level+row.indented-base);
                if (child==nested.end() || child->test!=j) {
                    append(std::move(row));
                    continue;
                }
                const auto &side=*child++;
                row.structure(chain ? RegionForm::ElseIf : RegionForm::Taken);
                append(std::move(row));
                for (auto k=side.block+1;k<side.last;++k) {
                    auto taken=view.row(k);
                    taken.indented=level+1;
                    append(std::move(taken));
                }
                chain=j+1<after && child!=nested.end() && child->test==j+1;
                if (!chain) {
                    const bool more=j+1<after;
                    append({.rva=view.row(side.last).rva,.kind=Kind::Text,.indented=level,
                            .op=nullptr,.text=more ? "} else {" : "}"});
                    if (more) ++level;
                }
            }
            while (level>depth+1)
                append({.rva=view.row(after).rva,.kind=Kind::Text,.indented=--level,.op=nullptr,.text="}"});
        };
        if (two) {
            indent(i+1,a.join,depth);
            append({.rva=view.row(a.block).rva,.kind=Kind::Text,.indented=depth,.op=nullptr,.text="} else {"});
        }
        indent(a.block+1,a.last+!a.rejoins,0);
        append({.rva=view.row(a.last).rva,.kind=Kind::Text,.indented=depth,.op=nullptr,.text="}"});
        i=a.join-1;
    }
    body.compact_rows=std::move(order);
}
} // namespace dfa::native
