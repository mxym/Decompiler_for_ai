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

bool condition(const Row &row) {
    return row.kind==Kind::Condition || row.kind==Kind::LoadedCondition;
}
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
        if (row.indented>=nesting_limit) return false;
        if (row.kind==Kind::Text) {
            if (row.text=="}") {
                if (!depth) return false;
                --depth;
            } else if (row.text=="do {") ++depth;
            else if (row.text=="} else {" && !depth) return false;
        } else if (condition(row)) {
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
        if (condition(row) && (row.op->guard || row.region==RegionForm::If) &&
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
} // namespace

// Keep the instruction order, expression identities and original RVAs.
// Enclose innermost regions first. No edge deletion, condition duplication
// or code movement is needed for a nested forward guard or a do/while.
void structure_regions(const Image &image,const FunctionCode &code,FunctionBody &body) {
    if (!code.has_targets || code.fragment || code.overlap || !code.local_branches_known() ||
        !code.jumps.empty() || !code.switches.empty()) return;
    auto &rows=body.rows;
    const auto end=code.ops.end();
    std::vector<Region> candidates;
    for (std::size_t i=0;i<rows.size();++i) {
        const auto &row=rows[i];
        if (!condition(row) || row.indented) continue;
        const auto &op=*row.op;
        if (op.guard || op.loop_latch || !op.direct || !op.destination ||
            (*op.direct<row.rva && op.destination->incoming!=op.branch_edges())) continue;
        const auto label=label_at(image,rows,*op.direct);
        if (label==rows.size() || label==i) continue;
        auto first=std::min(i,label),last=std::max(i,label);
        // Single statements already use inline guards where possible.
        // Wrapping a bare RET or another goto in braces adds a page row.
        if (last-first>row_limit || first+2>=last) continue;
        auto branch=code.ops.find(row.rva);
        for (unsigned j=0;j<2u*op.comparisons && branch!=end && &branch->second!=&op;++j) ++branch;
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
            rows[last].region=RegionForm::Latch;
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
            rows[first].region=RegionForm::While;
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
        rows[first].region=RegionForm::If;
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
} // namespace dfa::native
