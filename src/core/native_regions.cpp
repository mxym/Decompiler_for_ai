#include "native_function.hpp"
#include "native_decode.hpp"
#include "native_project.hpp"
#include <algorithm>

namespace dfa::native {
namespace {
using U32=std::uint32_t;
using Row=BodyRow;
using Kind=BodyRowKind;
using Iter=decltype(FunctionCode::ops)::const_iterator;
constexpr auto nesting_limit=4u;
constexpr auto row_limit=8u*default_native_limit;

bool target_label(const Row &row) {
    return row.count && row.kind==Kind::Text && row.text.starts_with('L');
}
std::size_t label_at(const Image &image,const std::vector<Row> &rows,U32 ip) {
    if (image.project && !image.project->label(ip).empty()) return rows.size();
    auto it=std::lower_bound(rows.begin(),rows.end(),ip,[](const Row &r,U32 at){return r.rva<at;});
    for (;it!=rows.end() && it->rva==ip;++it)
        if (target_label(*it)) return static_cast<std::size_t>(it-rows.begin());
    return rows.size();
}

// Every edge entering [first,after) is either its initial fall-through, one
// of the explicit transfers we are replacing, or a branch inside the range.
// Count physical predecessors, including incoming edges from other windows.
// An external call into the range must also prevent the transformation.
bool single_entry(const Image &image,const FunctionCode &code,Iter first,std::uint64_t after,
                  unsigned allowed=0) {
    const auto end=code.ops.end();
    if (first==end || first->first>=after) return false;
    const U32 begin=first->first;
    std::uint64_t incoming=0,inside=allowed;
    unsigned fuel=320;
    for (auto it=first;it!=end && it->first<after;++it) {
        if (!fuel--) return false;
        const auto &[ip,op]=*it;
        incoming+=op.incoming;
        const auto cat=op.ins.meta.category;
        if (op.direct && op.destination && *op.direct>=begin && *op.direct<after &&
            (cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR)) ++inside;
        const auto next=std::uint64_t(ip)+op.ins.length;
        if (next>after) return false;
        if (next==after) return incoming==inside;
        const auto following=std::next(it);
        if (following==end || following->first>=after || following->first!=next) {
            // Compilers leave unreachable alignment bytes after exits.
            if (!op.no_return && cat!=ZYDIS_CATEGORY_UNCOND_BR &&
                !terminal_instruction(op.ins,image.pe.subsystem)) return false;
            if (following==end || following->first>=after) return incoming==inside;
        }
    }
    return false;
}

// Enclose complete inner statements only. A marker left over from a
// different if/else or loop would change which condition controls its body.
bool balanced(const std::vector<Row> &rows,std::span<const std::uint8_t> closes,std::size_t a,std::size_t b) {
    if (a+1>=b || rows[a].indented || rows[b].indented) return false;
    unsigned depth=0;
    for (auto i=a+1;i<=b;++i) {
        if (!closes.empty()) {
            if (closes[i]>depth) return false;
            depth-=closes[i];
        }
        if (i==b) break;
        const auto &row=rows[i];
        if (!row.count) continue;
        // Do not wrap a dispatch or move its table header into another
        // region. Incoming counts still protect every case and re-entry.
        if (row.indented>=nesting_limit || row.kind==Kind::SwitchPage) return false;
        if (row.kind==Kind::Text) {
            if (row.text=="}") {
                if (!depth) return false;
                --depth;
            } else if (row.text=="do {") ++depth;
            else if (row.text=="} else {" && !depth) return false;
        } else if (row.conditional()) {
            if (row.region==RegionForm::Latch || row.op->loop_latch) {
                if (!depth) return false;
                --depth;
            } else if (row.region==RegionForm::If || row.region==RegionForm::While ||
                       (row.op->guard && !row.op->inline_guard)) ++depth;
        }
        if (depth>=nesting_limit) return false;
    }
    return !depth;
}

struct Region {
    std::size_t first,last;
    Iter branch;
    bool loop;
};

// A shared join still needs a label unless every extra edge belongs to
// a nested guard already printed inside this arm. Count fused comparisons
// once per real branch, never change the CFG's predecessor counts.
bool covered_join(const std::vector<Row> &rows,std::size_t first,std::size_t last) {
    const auto &owner=*rows[first].op;
    unsigned covered=owner.branch_edges();
    if (covered==owner.destination->incoming) return true;
    for (auto i=first+1;i<last;++i) {
        const auto &row=rows[i];
        if (row.conditional() && (row.op->guard || row.region==RegionForm::If) &&
            row.op->destination==owner.destination)
            covered+=row.op->branch_edges();
    }
    return covered==owner.destination->incoming;
}

// Leave explicit jumps to a shared return sequence for compact_results.
// A later pass can turn them into early returns without nesting the body.
bool epilogue(const FunctionCode &code,U32 ip) {
    auto it=code.ops.find(ip);
    for (unsigned n=0;n<20 && it!=code.ops.end() && it->first==ip;++n,++it) {
        const auto &op=it->second;
        const auto m=op.ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_RET) return true;
        if (m!=ZYDIS_MNEMONIC_POP && !((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_LEA) &&
            op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[0].reg.value==ZYDIS_REGISTER_RSP)) break;
        ip+=op.ins.length;
    }
    return false;
}

// The comparison must be the very first operation at the backward target.
// A load folded into the comparison therefore runs on every iteration.
bool while_header(const FunctionCode &code,const std::vector<Row> &rows,
                  std::span<const std::uint8_t> closes,std::size_t first,std::size_t last) {
    if (!first || first+2>=last || (!closes.empty() && closes[last])) return false;
    const auto &head=rows[first-1],&back=rows[last-1];
    if (!target_label(head) || head.indented || head.rva!=rows[first].rva ||
        back.kind!=Kind::Statement || back.op->ins.mnemonic!=ZYDIS_MNEMONIC_JMP ||
        back.op->direct!=head.rva || back.op->incoming || !back.op->destination ||
        back.op->destination->incoming!=1 || code.transfers.contains(back.rva)) return false;
    return balanced(rows,closes,first,last-1);
}

// Shared joins can close several guards and still need a real label.
// Expand once after all candidates have used their original row indexes.
void expand_closes(std::vector<Row> &rows,std::span<const std::uint8_t> closes,std::size_t extra) {
    auto dst=rows.size()+extra;
    rows.resize(dst);
    for (auto i=closes.size();i--;) {
        const auto ip=rows[i].rva;
        auto depth=unsigned(rows[i].indented)+(rows[i].text=="}");
        if (--dst!=i) rows[dst]=std::move(rows[i]);
        for (unsigned j=0;j<closes[i];++j)
            rows[--dst]={.rva=ip,.kind=Kind::Text,.indented=static_cast<std::uint8_t>(depth++),.op=nullptr,.text="}"};
        if (dst==i) break;
    }
}

// A loop can end inside a sequence of forward guards. Each guard still
// open at the last back edge must skip to the *same* exit. For example,
//   L: fetch; if (valid) { use; if (more) goto L; }
// becomes a loop with two exits. A continue always goes to the header,
// never to the bottom test. Keep several branches to one header together.
void guarded_loops(const Image &image,const FunctionCode &code,FunctionBody &body) {
    const auto &index=body.compact_rows;
    const auto size=index.empty() ? body.rows.size() : index.size();
    const auto original=body.rows.size();
    auto id=[&](std::size_t i){return index.empty() ? i : index[i];};
    auto row=[&](std::size_t i) -> const Row& {return body.compact_at(id(i));};
    auto jump=[](const Row &r) {
        return r.op && r.op->destination && r.op->direct && !r.compact_exit() &&
               r.region==RegionForm::None && !r.op->guard && !r.op->loop_latch &&
               (r.conditional() || (r.kind==Kind::Statement && r.op->ins.mnemonic==ZYDIS_MNEMONIC_JMP));
    };
    auto named=[&](U32 ip){return image.project && !image.project->label(ip).empty();};
    std::vector<std::size_t> order;
    auto append=[&](Row r) {
        order.push_back(original+body.alternatives.size());
        body.alternatives.push_back(std::move(r));
    };
    auto literal=[&](U32 ip,unsigned level,std::string text) {
        append({.rva=ip,.kind=Kind::Text,.indented=static_cast<std::uint8_t>(level),
                .op=nullptr,.text=std::move(text)});
    };
    std::size_t copied=0,budget=size*8;
    for (std::size_t i=0;i+2<size && budget;++i) {
        if (id(i)>=original || row(i).kind!=Kind::Text) continue;
        const bool existing=row(i).text=="do {";
        if (!existing && !target_label(row(i))) continue;
        const auto start=row(i).rva;
        const auto depth=row(i).indented;
        if (depth>=nesting_limit || row(i+1).rva!=start || named(start)) continue;
        const auto first=code.ops.find(start);
        if (first==code.ops.end() || !first->second.incoming ||
            (first==code.ops.begin() && image.go_code(start))) continue;

        std::array<std::size_t,nesting_limit> guards{};
        unsigned open=0,back=0;
        auto tail=i+1;
        for (;tail<size && tail-i<=row_limit && budget;++tail) {
            --budget;
            const auto &r=row(tail);
            if (id(tail)>=original || id(tail)<=id(tail-1) || r.rva<row(tail-1).rva ||
                r.indented<depth || r.indented>=nesting_limit || r.has_action()) break;
            if (r.kind==Kind::Text) {
                if (r.text=="}") {
                    if (!open) break;
                    --open;
                } else if (r.text=="do {" || r.text=="} else {") break;
                if (r.indented!=depth+open+existing) break;
                continue;
            }
            if (existing && r.region==RegionForm::Latch) {
                if (!open && r.indented==depth && r.op->direct==start) back=r.op->branch_edges();
                break;
            }
            if (r.indented!=depth+open+existing || (r.region!=RegionForm::None && r.region!=RegionForm::If) ||
                (r.op && r.op->loop_latch)) break;
            if (r.conditional() && (r.region==RegionForm::If || (r.op->guard && !r.op->inline_guard))) {
                if (open==guards.size() || r.compact_exit()) break;
                guards[open++]=tail;
            } else if (jump(r) && r.op->direct==start) {
                back+=r.op->branch_edges();
                if (back>=first->second.incoming) break;
            }
        }
        if (tail>=size || tail==i+1 || back!=first->second.incoming) continue;
        const auto &latch=row(tail);
        if (existing ? latch.region!=RegionForm::Latch :
            (!open && back==latch.op->branch_edges() && latch.conditional())) continue;
        // Locate the actual transfer. A condition can start with a folded
        // load and include several comparisons sharing this destination.
        auto last=code.ops.find(latch.rva);
        for (unsigned n=0;n<=latch.branch_lookahead() && last!=code.ops.end() &&
             &last->second!=latch.op;++n) ++last;
        if (last==code.ops.end() || &last->second!=latch.op ||
            code.ops.at(latch.rva).incoming || code.transfers.contains(last->first)) continue;
        const auto after=std::uint64_t(last->first)+last->second.ins.length;
        if (code.intersects_dispatch(first->first,after) || !single_entry(image,code,first,after)) continue;
        const auto following=std::next(last);
        const bool adjacent=following!=code.ops.end() && (following->first==after || !latch.conditional());
        if (open && (!adjacent || tail+open>=size)) continue;
        const auto exit=adjacent ? following->first : 0u;
        bool valid=true;
        unsigned exits=0;
        for (unsigned j=0;j<open;++j) {
            const auto &head=row(guards[j]);
            const auto &close=row(tail+open-j);
            if (head.op->direct!=exit || close.rva!=exit || close.kind!=Kind::Text ||
                close.text!="}" || close.indented!=head.indented || id(tail+open-j)>=original) valid=false;
            exits+=head.op->branch_edges();
        }
        if (!valid) continue;
        const auto &test=row(i+1);
        const bool first_exit=adjacent && jump(test) && test.conditional() &&
                              test.op->direct==exit && !named(exit);
        if (existing && !first_exit) continue;
        const bool pretest=first_exit || (open && guards[0]==i+1);
        if (order.empty()) order.reserve(size);
        while (copied<i) order.push_back(id(copied++));
        if (!pretest) literal(start,depth,"while (true) {");
        unsigned used=0;
        for (auto j=i+1;j<tail;++j) {
            auto r=row(j);
            if (first_exit && j==i+1) {
                r.structure(RegionForm::While);
                r.indented=depth;
                exits+=r.op->branch_edges();
            } else if (used<open && guards[used]==j) {
                const bool header=pretest && !used;
                r.structure(header ? RegionForm::While : RegionForm::BreakIf);
                r.indented=static_cast<std::uint8_t>(depth+!header);
                ++used;
            } else {
                r.indented=static_cast<std::uint8_t>(r.indented+!existing-used);
                if (jump(r) && (r.op->direct==start ||
                    (adjacent && r.op->direct==exit && !named(exit)))) {
                    const bool repeat=r.op->direct==start;
                    if (!repeat) exits+=r.op->branch_edges();
                    if (!r.conditional()) {
                        literal(r.rva,r.indented,repeat ? "continue" : "break");
                        continue;
                    }
                    r.structure(repeat ? RegionForm::ContinueIf : RegionForm::BreakIf);
                }
            }
            append(std::move(r));
        }
        if (latch.conditional()) {
            auto test=latch;
            test.structure(RegionForm::BreakUnless);
            test.indented=depth+1;
            append(std::move(test));
        }
        literal(last->first,depth,"}");
        i=tail+open;
        if (adjacent && exits && following->second.incoming==exits && i+1<size &&
            target_label(row(i+1)) && row(i+1).rva==exit && !named(exit)) ++i;
        copied=i+1;
    }
    if (!order.empty()) {
        while (copied<size) order.push_back(id(copied++));
        body.compact_rows=std::move(order);
    }
}
} // namespace

// Keep the instruction order, expression identities and original RVAs.
// Enclose innermost regions first. No edge deletion, condition duplication
// or code movement is needed for a nested forward guard or a do/while.
void structure_regions(const Image &image,const FunctionCode &code,FunctionBody &body) {
    // This pass keeps instructions in address order. A resumed INT3 can
    // only reach the already decoded instruction immediately after it.
    if (!code.has_targets || code.fragment || code.overlap || !code.guard_entries_known()) return;
    auto &rows=body.rows;
    const auto end=code.ops.end();
    std::vector<Region> candidates;
    for (std::size_t i=0;i<rows.size();++i) {
        const auto &row=rows[i];
        if (!row.conditional() || row.indented) continue;
        const auto &op=*row.op;
        if (op.guard || op.loop_latch || !op.direct || !op.destination ||
            (*op.direct<row.rva && op.destination->incoming!=op.branch_edges())) continue;
        const auto label=label_at(image,rows,*op.direct);
        if (label==rows.size() || label==i) continue;
        auto first=std::min(i,label),last=std::max(i,label);
        // Single statements already use inline guards where possible.
        // Wrapping a bare RET or another goto in braces adds a page row.
        // Folding a temporary into an inner test must not introduce a
        // second goto where that load was already inside an outer guard.
        const bool nested=label==i+2 && rows[i+1].kind==Kind::LoadedCondition &&
                          op.destination->incoming==op.branch_edges();
        if (last-first>row_limit || (first+2>=last && !nested)) continue;
        auto branch=code.ops.find(row.rva);
        for (unsigned j=0;j<row.branch_lookahead() && branch!=end && &branch->second!=&op;++j) ++branch;
        if (branch==end || &branch->second!=&op) continue;
        candidates.push_back({first,last,branch,label<i});
    }
    std::sort(candidates.begin(),candidates.end(),[](const auto &a,const auto &b) {
        return std::pair{a.last-a.first,a.first}<std::pair{b.last-b.first,b.first};
    });
    bool erased=false;
    std::vector<std::uint8_t> closes;
    std::size_t extra=0;
    for (const auto &[first,last,branch,loop]:candidates) {
        auto &marker=rows[loop ? first : last];
        if (!target_label(marker) || !balanced(rows,closes,first,last)) continue;
        const auto &op=branch->second;
        const auto after=std::uint64_t(branch->first)+op.ins.length;
        if (loop) {
            if (!single_entry(image,code,code.ops.find(marker.rva),after)) continue;
            marker.text="do {";
            rows[last].structure(RegionForm::Latch);
            for (auto i=first+1;i<last;++i) ++rows[i].indented;
            continue;
        }
        auto begin=std::next(branch);
        if (begin==end || begin->first!=after ||
            !single_entry(image,code,begin,marker.rva,op.pair==FunctionOp::Bypass)) continue;
        const bool covered=covered_join(rows,first,last);
        auto close=last;
        auto &bridge=rows[last-1];
        if (while_header(code,rows,closes,first,last) && label_at(image,rows,rows[first].rva)==first-1) {
            rows[first-1].count=0;
            rows[first].structure(RegionForm::While);
            bridge.kind=Kind::Text;
            bridge.op=nullptr;
            bridge.text="}";
            for (auto i=first+1;i<last-1;++i) ++rows[i].indented;
            if (covered) marker.count=0;
            erased=true;
            continue;
        }
        if (!covered && epilogue(code,marker.rva)) continue;
        if (covered && (closes.empty() || !closes[last]) &&
            last+1<rows.size() && rows[last+1].rva==marker.rva &&
            bridge.kind==Kind::Statement && bridge.op->ins.mnemonic==ZYDIS_MNEMONIC_JMP &&
            bridge.op->direct && bridge.op->destination && bridge.op->destination->incoming==1 &&
            !bridge.op->incoming && *bridge.op->direct>marker.rva &&
            !code.transfers.contains(bridge.rva) && !bridge.indented) {
            const auto join=label_at(image,rows,*bridge.op->direct);
            if (join<rows.size() && join>last+1 && join-first<=row_limit && balanced(rows,closes,last,join) &&
                single_entry(image,code,code.ops.find(marker.rva),*bridge.op->direct,op.branch_edges())) close=join;
        }
        rows[first].structure(RegionForm::If);
        if (close!=last) {
            bridge.kind=Kind::Text;
            bridge.op=nullptr;
            bridge.text="} else {";
            marker.count=0;
            erased=true;
        }
        for (auto i=first+1;i<close;++i) if (close==last || i!=last-1) ++rows[i].indented;
        if (covered) rows[close].text="}";
        else {
            if (closes.empty()) closes.resize(rows.size());
            ++closes[close];
            ++extra;
        }
    }
    if (extra) expand_closes(rows,closes,extra);
    if (erased) std::erase_if(rows,[](const Row &row){return !row.count;});
}

// A compiler can place the test after the body and enter it with a
// forward JMP. Moving the test to the top preserves zero iterations.
// Only the compact view changes, so explicit decompilation and assembly
// still provide the original order.
void compact_loops(const Image &image,const FunctionCode &code,FunctionBody &body) {
    if (!code.back_edge || code.overlap || code.fragment || !code.partial.empty() ||
        !code.jumps.empty() || !code.local_dispatch_closed() || (image.project && image.project->has_comments())) return;
    const auto &index=body.compact_rows;
    const auto size=index.empty() ? body.rows.size() : index.size();
    auto id=[&](std::size_t i) {return index.empty() ? i : index[i];};
    auto row=[&](std::size_t i) -> const Row & {return body.compact_at(id(i));};
    auto named=[&](U32 ip) {return image.project && !image.project->label(ip).empty();};
    auto branch=[](const Row &r) {
        return r.conditional() && !r.compact_exit() && r.region==RegionForm::None &&
               !r.op->guard && !r.op->loop_latch && r.op->destination;
    };
    std::vector<std::size_t> order;
    std::size_t copied=0;
    for (std::size_t i=0;i+4<size;++i) {
        const auto &jump=row(i);
        if (id(i)>=body.rows.size() || jump.kind!=Kind::Statement || jump.op->ins.mnemonic!=ZYDIS_MNEMONIC_JMP ||
            !jump.op->destination || !jump.op->direct || jump.compact_exit() ||
            jump.indented>=nesting_limit ||
            code.transfers.contains(jump.rva)) continue;
        const auto depth=jump.indented;
        const auto &start=row(i+1);
        if (id(i+1)>=body.rows.size() || !target_label(start) || start.indented!=depth || named(start.rva)) continue;
        const auto first=code.ops.find(start.rva);
        if (first==code.ops.begin() || first==code.ops.end() || &std::prev(first)->second!=jump.op) continue;

        // A conditional entry can jump over both a bypass JMP and the
        // update. Keep the bypass as the action of the inverted initial
        // test. It must not run again with the per-iteration condition.
        auto entry=i;
        if (i>copied && id(i-1)<body.rows.size() && !jump.op->incoming && !named(jump.rva)) {
            const auto &gate=row(i-1);
            const auto jmp=std::prev(first);
            if (branch(gate) && gate.indented==depth && !gate.has_action() && gate.op->direct &&
                *gate.op->direct>start.rva && gate.op->direct!=jump.op->direct &&
                jmp!=code.ops.begin() && &std::prev(jmp)->second==gate.op &&
                std::prev(jmp)->first+gate.op->ins.length==jmp->first) entry=i-1;
        }
        const auto &enter=*row(entry).op;
        const auto test=*enter.direct;
        if (start.rva>=test || named(test)) continue;

        // The body must consist of complete statements and have no inner
        // loop that could capture a break or continue. A detached block
        // already moved by compact_alternatives must not straddle this cut.
        auto check=i+2;
        unsigned to_test=enter.branch_edges(),open=0;
        std::size_t flatten=size;
        for (;check<size && check-i<=row_limit;++check) {
            const auto &r=row(check);
            if (id(check)>=body.rows.size() || r.rva<row(check-1).rva ||
                r.indented<depth || r.indented>=nesting_limit) break;
            if (r.rva>=test && target_label(r)) break;
            if (r.rva>test || (r.rva==test && r.text!="}")) break;
            if (r.region==RegionForm::While || r.region==RegionForm::Latch ||
                (r.op && r.op->loop_latch)) break;
            if (r.kind==Kind::Text) {
                if (r.text=="do {") break;
                if (r.text=="}" || r.text=="} else {") {
                    if (!open) break;
                    if (r.text=="}") --open;
                }
            } else if (r.conditional() && (r.region==RegionForm::If ||
                                       (r.op->guard && !r.op->inline_guard))) ++open;
            if (r.conditional() && r.op->direct==test &&
                (branch(r) || r.op->guard || r.region==RegionForm::If)) {
                to_test+=r.op->branch_edges();
                // An existing outer if ending immediately before the
                // test can skip the remainder by continuing instead.
                if (r.region==RegionForm::If && r.indented==depth) flatten=check;
            }
        }
        if (open || check>=size || check-i>row_limit || check==i+2 || !target_label(row(check)) ||
            row(check).rva!=test || row(check).indented!=depth || enter.destination->incoming!=to_test) continue;
        if (flatten!=size) {
            const auto &close=row(check-1);
            if (close.kind!=Kind::Text || close.text!="}" || close.rva!=test || close.indented!=depth) continue;
            bool enclosed=true;
            for (auto j=flatten+1;j<check-1;++j)
                if (row(j).indented<=depth) enclosed=false;
            if (!enclosed) continue;
        }

        // A load, update or early exit before the back edge runs before
        // every test. Keep these operations together at the loop head.
        auto tail=check+1;
        for (;tail<size && tail-check<=12;++tail) {
            const auto &r=row(tail);
            if (id(tail)>=body.rows.size() || r.indented!=depth || r.rva<row(tail-1).rva ||
                r.kind==Kind::Text || r.compact_exit() || !r.op || r.op->no_return) break;
            if (branch(r) && r.op->direct!=start.rva && !r.has_action()) continue;
            if (r.conditional() ||
                r.op->ins.meta.category==ZYDIS_CATEGORY_COND_BR ||
                r.op->ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR ||
                terminal_instruction(r.op->ins,image.pe.subsystem)) break;
        }
        if (tail>=size || tail-check>12 || id(tail)>=body.rows.size() || row(check+1).rva!=test) continue;
        auto head=row(tail);
        if (!branch(head) || head.indented!=depth || head.op->direct!=start.rva ||
            first->second.incoming!=head.op->branch_edges()) continue;
        auto last=code.ops.find(head.rva);
        for (unsigned n=0;n<head.branch_lookahead() && last!=code.ops.end() &&
             &last->second!=head.op;++n) ++last;
        if (last==code.ops.end() || &last->second!=head.op || code.transfers.contains(last->first)) continue;
        const auto after=std::uint64_t(last->first)+last->second.ins.length;
        if (code.intersects_dispatch(row(entry).rva,after) ||
            !single_entry(image,code,first,after,enter.branch_edges())) continue;

        if (order.empty()) order.reserve(size);
        while (copied<entry) order.push_back(id(copied++));
        auto append=[&](Row r) {
            order.push_back(body.rows.size()+body.alternatives.size());
            body.alternatives.push_back(std::move(r));
        };
        if (entry!=i) {
            auto gate=row(entry);
            gate.structure(RegionForm::If);
            gate.inline_action=static_cast<std::uint32_t>(id(i)+1);
            append(std::move(gate));
        }
        unsigned exits=0;
        if (tail==check+1) head.structure(RegionForm::WhileTaken);
        else {
            append({.rva=entry==i ? jump.rva : test,.kind=Kind::Text,.indented=depth,.op=nullptr,.text="while (true) {"});
            for (auto j=check+1;j<tail;++j) {
                auto r=row(j);
                ++r.indented;
                if (branch(r) && r.op->direct==after && !named(*r.op->direct)) {
                    exits+=r.op->branch_edges();
                    r.structure(RegionForm::BreakIf);
                }
                append(std::move(r));
            }
            ++head.indented;
            head.structure(RegionForm::BreakUnless);
        }
        append(std::move(head));
        for (auto j=i+2;j<check-(flatten!=size);++j) {
            auto r=row(j);
            if (j<=flatten) ++r.indented;
            if (j==flatten) r.structure(RegionForm::ContinueIf);
            else if (branch(r)) {
                if (r.op->direct==after && !named(*r.op->direct)) {
                    exits+=r.op->branch_edges();
                    r.structure(RegionForm::BreakIf);
                } else if (r.op->direct==test) r.structure(RegionForm::ContinueIf);
            }
            append(std::move(r));
        }
        append({.rva=last->first,.kind=Kind::Text,.indented=depth,.op=nullptr,.text="}"});
        i=tail;
        if (exits && i+1<size && target_label(row(i+1)) && row(i+1).rva==after) {
            const auto next=std::next(last);
            if (next!=code.ops.end() && next->first==after && next->second.incoming==exits) ++i;
        }
        copied=i+1;
    }
    if (!order.empty()) {
        while (copied<size) order.push_back(id(copied++));
        body.compact_rows=std::move(order);
    }
    guarded_loops(image,code,body);
}
} // namespace dfa::native
