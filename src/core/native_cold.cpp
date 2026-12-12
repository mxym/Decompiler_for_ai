#include "native_function.hpp"
#include "native_decode.hpp"
#include "native_project.hpp"
#include <algorithm>
#include <array>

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
    const FunctionBody &body;
    std::size_t size;

    std::size_t original(std::size_t i) const {
        return body.compact_rows.empty() ? i : body.compact_rows[i];
    }
    const Row &row(std::size_t i) const { return body.rows[original(i)]; }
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
    // Require one basic block in the original instruction stream, not
    // merely in the compact view (which can hide stack restoration).
    It last_op(It first) const {
        auto it=first;
        for (unsigned n=0;n<64;++n) {
            const auto &[ip,op]=*it;
            if (op.ins.meta.category==ZYDIS_CATEGORY_COND_BR || named(ip)) break;
            if (stops(op)) return it;
            ++it;
            if (it==code.ops.end() || it->first!=std::uint64_t(ip)+op.ins.length || it->second.incoming) break;
        }
        return code.ops.end();
    }
    bool plain(std::size_t a,std::size_t b,unsigned indent) const {
        for (;a<b;++a) {
            const auto &r=row(a);
            if (r.kind==Kind::Text || r.indented!=indent || r.region!=RegionForm::None ||
                r.kind==Kind::Condition || r.kind==Kind::LoadedCondition) return false;
        }
        return true;
    }
    bool fallthrough(const Row &head,U32 join) const {
        auto it=code.ops.find(head.rva);
        for (unsigned j=0;j<2u*head.op->comparisons && it!=code.ops.end() && &it->second!=head.op;++j) ++it;
        if (it==code.ops.end() || &it->second!=head.op) return false;
        std::uint64_t ip=std::uint64_t(it->first)+it->second.ins.length;
        for (unsigned n=0;ip<join && n<64;++n) {
            ++it;
            if (it==code.ops.end() || it->first!=ip || it->second.incoming || named(it->first) ||
                stops(it->second) || it->second.ins.meta.category==ZYDIS_CATEGORY_COND_BR) return false;
            ip+=it->second.ins.length;
        }
        return ip==join;
    }
};

struct Arm {
    std::size_t test,block,last,join;
    bool rejoins;
};
std::optional<Arm> analyze(const Layout &view,std::size_t test) {
    const auto &head=view.row(test);
    if ((head.kind!=Kind::Condition && head.kind!=Kind::LoadedCondition) ||
        head.region!=RegionForm::None || head.indented>=4 || head.result_bits) return {};
    const auto &op=*head.op;
    if (op.guard || op.loop_latch || !op.direct || *op.direct<=head.rva || !op.destination ||
        op.destination->incoming!=op.branch_edges()) return {};
    const auto block=view.label(*op.direct);
    if (block==view.size || block<=test+1 || view.row(block).indented) return {};
    const auto start=view.code.ops.find(*op.direct);
    if (start==view.code.ops.end() || start==view.code.ops.begin() ||
        !view.stops(std::prev(start)->second)) return {};
    const auto exit=view.last_op(start);
    if (exit==view.code.ops.end()) return {};
    // Calls, a return or the final transfer must all stay in the view.
    // An elided jump to a physically adjacent block is a fall-through here.
    const auto &[ip,tail]=*exit;
    if (tail.folded || view.code.transfers.contains(ip)) return {};
    auto last=block;
    while (last+1<view.size && view.row(last+1).rva<=ip) ++last;
    if (last==block || !view.plain(block+1,last+1,0)) return {};
    const auto &final=view.row(last);
    if (tail.ins.mnemonic==ZYDIS_MNEMONIC_JMP) {
        if (final.op!=&tail || final.kind!=Kind::Statement || final.result_bits) return {};
        if (tail.destination && tail.direct && *tail.direct>head.rva && *tail.direct<*op.direct &&
            last>block+1 && last-block<=18) {
            const auto join=view.label(*tail.direct);
            if (join>test && join<block && join-test<=17 && view.row(join).indented==head.indented &&
                view.plain(test+1,join,head.indented) && view.fallthrough(head,*tail.direct))
                return Arm{test,block,last,join,true};
        }
        // Do not trade a single transfer for an empty conditional.
        if (last==block+1) return {};
    } else if (final.op!=&tail && !final.result_bits) return {};
    // Preserve the final transfer if the continuation is elsewhere.
    // Keep large cold paths outside the first page of the hot path.
    if (last-block>6) return {};
    return Arm{test,block,last,test+1,false};
}

} // namespace

void compact_alternatives(const Image &image,const FunctionCode &code,FunctionBody &body) {
    if (!code.has_targets || code.overlap || code.fragment || !code.partial.empty() ||
        !code.jumps.empty() || !code.switches.empty() || (image.project && image.project->has_comments())) return;
    const Layout view{image,code,body,body.compact_rows.empty() ? body.rows.size() : body.compact_rows.size()};
    std::vector<Arm> arms;
    for (std::size_t i=0;i<view.size;++i) {
        if (const auto arm=analyze(view,i)) arms.push_back(*arm);
    }
    if (arms.empty()) return;

    // Each interval is a straight line with no interior labels or
    // conditional transfers. Its sole predecessor is its own test.
    std::vector<bool> omit(view.size);
    for (const auto &a:arms) {
        for (auto j=a.block;j<=a.last;++j) omit[j]=true;
        if (a.rejoins && view.row(a.last).op->destination->incoming==1) omit[a.join]=true;
    }
    auto &extra=body.alternatives;
    std::vector<std::size_t> order;
    order.reserve(view.size);
    auto append=[&](Row row) {
        order.push_back(body.rows.size()+extra.size());
        extra.push_back(std::move(row));
    };
    auto next=arms.begin();
    for (std::size_t i=0;i<view.size;++i) {
        if (omit[i]) continue;
        if (next==arms.end() || next->test!=i) {
            order.push_back(view.original(i));
            continue;
        }
        const auto &a=*next++;
        auto head=view.row(i);
        const auto depth=head.indented;
        const bool two=a.join>i+1;
        head.region=two ? RegionForm::If : RegionForm::Taken;
        append(std::move(head));
        auto indent=[&](std::size_t first,std::size_t after) {
            for (auto j=first;j<after;++j) {
                auto row=view.row(j);
                row.indented=depth+1;
                append(std::move(row));
            }
        };
        if (two) {
            indent(i+1,a.join);
            append({.rva=view.row(a.block).rva,.kind=Kind::Text,.indented=depth,.op=nullptr,.text="} else {"});
        }
        indent(a.block+1,a.last+!a.rejoins);
        append({.rva=view.row(a.last).rva,.kind=Kind::Text,.indented=depth,.op=nullptr,.text="}"});
        i=a.join-1;
    }
    body.compact_rows=std::move(order);

    // A moved call can now be the first use of its imported module.
    std::array<U32,64> seen{};
    for (auto index:body.compact_rows) {
        auto &row=body.compact_at(index);
        if (!row.op || row.op->ins.mnemonic!=ZYDIS_MNEMONIC_CALL || !row.op->direct) continue;
        const auto target=*row.op->direct;
        auto &slot=seen[(target>>3)%seen.size()];
        row.repeated_call=target && target==slot;
        slot=target;
    }
}
} // namespace dfa::native
