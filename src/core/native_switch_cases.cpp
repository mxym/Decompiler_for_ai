#include "native_function.hpp"
#include <algorithm>
#include <array>
#include <optional>

namespace dfa::native {
namespace {
using Kind=BodyRowKind;
using U32=std::uint32_t;
using Position=std::size_t;

// A scheduled group of independent switch arms can often be written as
// case => assignment. A case always transfers to the same continuation,
// never implicitly into the next case. Keep one address and source set per
// action. The full slot-to-address table remains available separately.
struct Arm {
    U32 target,tail=0;
    Position input;
    unsigned matches=0;
    std::string keys;
    const FunctionOp *branch=nullptr;
};

struct Selection {
    std::array<Arm,32> arms{};
    unsigned count=0;
    U32 join=0;
    Position after=0;

    bool collect(const SwitchTable &table) {
        if (table.prefix || table.roots_only || table.possible() || !table.other_local.empty() ||
            table.targets.size()>64 || table.distinct_targets<2 || table.distinct_targets>arms.size()) return false;
        for (Position i=0;i<table.targets.size();) {
            const auto pc=table.targets[i];
            if (pc==table.otherwise) return false;
            auto it=std::find_if(arms.begin(),arms.begin()+count,[&](auto &a){return a.target==pc;});
            if (it==arms.begin()+count) {
                if (count==arms.size()) return false;
                it->target=pc;
                ++count;
            }
            const auto first=i++;
            while (i<table.targets.size() && table.targets[i]==pc) ++i;
            if (it->matches) it->keys+=',';
            it->matches+=static_cast<unsigned>(i-first);
            it->keys+=std::to_string(first);
            if (i>first+1) it->keys+=".."+std::to_string(i-1);
        }
        return count==table.distinct_targets;
    }
};

bool register_update(const BodyRow &row,bool compact=true) {
    if ((row.kind!=Kind::Statement && row.kind!=Kind::Assembly) ||
        !row.op || row.count!=1 || (compact && (!row.compact_label || row.compact_count!=1 || row.compact_exit())) ||
        row.region!=RegionForm::None || row.result_bits || row.projected_calls || row.late_preview) return false;
    const auto &op=*row.op;
    const auto &ins=op.ins;
    if (op.non_branch_entry || op.remote_label || op.guard || op.loop_latch || op.loop_head || op.folded ||
        op.names || op.no_return || !ins.operand_count_visible || op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        (op.ops[0].size!=32 && op.ops[0].size!=64) || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
        (ins.attributes&(ZYDIS_ATTRIB_HAS_SEGMENT|ZYDIS_ATTRIB_HAS_LOCK))) return false;
    const auto dst=gpr_number(op.ops[0].reg.value);
    if (dst<0 || dst==4) return false;
    for (unsigned i=1;i<ins.operand_count_visible;++i) {
        const auto &src=op.ops[i];
        if (src.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            if (gpr_number(src.reg.value)<0) return false;
        } else if (src.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || src.imm.is_relative) return false;
    }
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_XOR: case ZYDIS_MNEMONIC_NOT:
    case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_NEG:
    case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_ROL:
    case ZYDIS_MNEMONIC_ROR: case ZYDIS_MNEMONIC_SHL: case ZYDIS_MNEMONIC_SHR:
    case ZYDIS_MNEMONIC_SAR: case ZYDIS_MNEMONIC_INC: case ZYDIS_MNEMONIC_DEC: return true;
    case ZYDIS_MNEMONIC_IMUL: return ins.operand_count_visible>=2;
    default: return false;
    }
}

std::optional<U32> continuation(const FunctionCode &code,const BodyRow &action,Arm &arm) {
    // Incoming counts do not include physical fall-through. Rule that
    // out independently before removing an arm's address label.
    auto it=code.ops.find(action.rva);
    if (it==code.ops.end() || it==code.ops.begin() || &it->second!=action.op) return {};
    const auto &[prior,previous]=*std::prev(it);
    if (std::uint64_t(prior)+previous.ins.length==it->first && !previous.no_return &&
        previous.ins.meta.category!=ZYDIS_CATEGORY_UNCOND_BR &&
        previous.ins.meta.category!=ZYDIS_CATEGORY_RET) return {};
    auto next=std::uint64_t(action.rva)+action.op->ins.length;
    if (++it==code.ops.end() || it->first!=next) return {};
    while (it->second.ins.mnemonic==ZYDIS_MNEMONIC_NOP && !it->second.incoming &&
           !it->second.non_branch_entry && !it->second.remote_label) {
        next+=it->second.ins.length;
        if (++it==code.ops.end() || it->first!=next) return {};
    }
    const auto &tail=it->second;
    U32 join=it->first;
    if (tail.ins.mnemonic==ZYDIS_MNEMONIC_JMP) {
        if (tail.incoming || tail.non_branch_entry || !tail.direct || !tail.destination ||
            (tail.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR && tail.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_SHORT) ||
            code.transfers.contains(it->first)) return {};
        arm.tail=it->first;
        arm.branch=&tail;
        join=*tail.direct;
    }
    if (join==action.rva || code.intersects_dispatch(action.rva,next+(arm.branch ? tail.ins.length : 0))) return {};
    return join;
}

bool check_group(const FunctionCode &code,FunctionBody &body,const std::vector<Position> &ids,
                 Position pos,const SwitchTable &table,Selection &result) {
    auto row=[&](Position i)->const BodyRow & {return body.compact_at(ids[i]);};
    const auto &dispatch=row(pos);
    const auto depth=dispatch.indented;
    if (dispatch.first_case || dispatch.compact_label || !result.collect(table)) return false;
    // One switch may occupy several output rows. Verify each piece and
    // never absorb an independent label or the start of the next switch.
    const auto pages=table.case_pages.size()+1;
    for (Position next=dispatch.compact_count;next<pages;) {
        if (!next || ++pos>=ids.size()) return false;
        const auto &page=row(pos);
        if (page.kind!=Kind::SwitchPage || page.rva!=dispatch.rva || page.compact_label ||
            page.indented!=depth || page.first_case!=table.case_pages[next-1] ||
            !page.compact_count || page.compact_count>pages-next) return false;
        next+=page.compact_count;
    }
    unsigned seen=0, actions=result.count;
    for (unsigned i=0;i<actions;++i) {
        if (++pos>=ids.size()) return false;
        const auto &action=row(pos);
        if (action.indented!=depth || !register_update(action) || code.transfers.contains(action.rva)) return false;
        const auto end=result.arms.begin()+result.count;
        auto item=std::find_if(result.arms.begin(),end,[&](const Arm &arm){return arm.target==action.rva;});
        if (item==end || item->matches!=action.op->incoming) return false;
        const auto bit=1u<<(item-result.arms.begin());
        if (seen&bit) return false;
        seen|=bit;
        item->input=ids[pos];
        const auto common=continuation(code,action,*item);
        if (!common || *common==dispatch.rva || (i && result.join!=*common)) return false;
        const auto join=*common;
        // A case that performs no update may jump straight to the common
        // continuation. Keep an explicit key for it with its actual target.
        if (!i && std::find(table.targets.begin(),table.targets.end(),join)!=table.targets.end()) --actions;
        result.join=join;
        if (pos+1>=ids.size()) return false;
        const auto &transfer=row(pos+1);
        const bool visible=transfer.indented==depth && !transfer.compact_label &&
            ((transfer.kind==Kind::Text && transfer.text=="goto L"+hex_rva(join)) ||
             (item->branch && transfer.kind==Kind::Statement && transfer.op==item->branch && !transfer.compact_exit()));
        if (i+1==actions) {
            if (!visible) {
                // The scheduler can omit the last JMP only if the shared
                // block is next, possibly beyond enclosing closing braces.
                auto k=pos+1;
                while (k<ids.size() && row(k).kind==Kind::Text && row(k).text=="}") ++k;
                if (k==ids.size() || row(k).rva!=join) return false;
            }
        } else {
            if (!visible) return false;
            ++pos;
        }
    }
    result.after=pos+1;
    return true;
}
} // namespace

void compact_case_updates(const Image &image,const FunctionCode &code,FunctionBody &body) {
    if (image.project || code.switches.empty() || !code.local_dispatch_closed() ||
        !code.jumps.empty() || body.split_entry || body.compact_rows.empty()) return;
    const auto &ids=body.compact_rows;
    std::vector<Position> output;
    Position copied=0;
    const auto emit=[&](BodyRow row) {
        output.push_back(body.rows.size()+body.alternatives.size());
        body.alternatives.push_back(std::move(row));
    };
    for (Position i=0;i<ids.size();++i) {
        const auto &r=body.compact_at(ids[i]);
        if (r.kind!=Kind::SwitchPage || r.first_case) continue;
        const auto &table=code.switches.at(r.rva);
        Selection group;
        if (!check_group(code,body,ids,i,table,group)) continue;
        if (output.empty()) output.reserve(ids.size());
        output.insert(output.end(),ids.begin()+copied,ids.begin()+i);
        const auto depth=r.indented;
        const auto pc=r.rva;
        BodyRow header{.rva=pc,.kind=Kind::Text,.indented=depth,.op=nullptr,
                       .text="switch ("+table.selector+" at +0x"+hex_rva(table.compare)+") {"};
        body.include_source(header,ids[i]);
        emit(std::move(header));
        for (unsigned j=0;j<group.count;++j) {
            const auto &arm=group.arms[j];
            auto key=arm.matches==1 ? arm.keys : "["+arm.keys+"]";
            key+=":+0x"+hex_rva(arm.target);
            if (arm.target==group.join) {
                BodyRow direct{.rva=pc,.kind=Kind::Text,.indented=static_cast<std::uint8_t>(depth+1),
                               .op=nullptr,.text=std::move(key)};
                body.include_source(direct,ids[i]);
                emit(std::move(direct));
                continue;
            }
            auto action=body.compact_at(arm.input);
            action.compact_label=false;
            action.text.clear();
            BodyRow row{.rva=arm.target,.kind=Kind::Text,.saved_input=action.saved_input,
                        .indented=static_cast<std::uint8_t>(depth+1),.op=nullptr,
                        .text=key+" => "+compact_operation(image,code,body,std::move(action))};
            body.include_source(row,arm.input);
            if (arm.branch && body.track_sources) {
                // A layout can make the last physical jump fall through, or
                // synthesize a goto for a physical fall-through. Record only
                // the branch that really exists in the instruction stream.
                body.include_source(row,body.rows.size()+body.alternatives.size());
                body.alternatives.push_back({.rva=arm.tail,.kind=Kind::Statement,.op=arm.branch,.text={}});
            }
            emit(std::move(row));
        }
        emit({.rva=pc,.kind=Kind::Text,.indented=depth,.op=nullptr,
              .text=table.otherwise ? "default:+0x"+hex_rva(*table.otherwise)+" }" : "}"});
        copied=group.after;
        i=copied-1;
    }
    if (!output.empty()) {
        output.insert(output.end(),ids.begin()+copied,ids.end());
        body.compact_rows=std::move(output);
    }
}
// The full view retains the table slot coordinates, the exact assignment
// spelling, its own direct JMP in the source map and one common exit.
// Collect by physical labels rather than by a particular scheduler order.
// For a cold island elsewhere in the function, erase only the private
// label, the single update and the validated transfer. No other row moves.
void order_case_updates(const Image &image,const FunctionCode &code,FunctionBody &body) {
    if (image.project || code.switches.empty() || !code.local_dispatch_closed() ||
        !code.jumps.empty() || body.split_entry || body.rows.size()>16384 || !body.ordered_rows.empty()) return;
    const auto &rows=body.rows;
    std::map<U32,Position> labels;
    std::vector<Position> dispatches;
    for (Position i=0;i<rows.size();++i) {
        const auto &r=rows[i];
        if (r.kind==Kind::SwitchPage && !r.first_case) dispatches.push_back(i);
        if (r.kind==Kind::Text && r.text.starts_with('L') && r.text.ends_with(':')) {
            if (r.text!="L"+hex_rva(r.rva)+":" || !labels.emplace(r.rva,i).second) return;
        }
    }
    struct Plan {Position pos,pages;Selection selection;};
    std::vector<Plan> plans;
    std::vector<bool> skip;
    for (auto pos:dispatches) {
        const auto &dispatch=rows[pos];
        const auto &table=code.switches.at(dispatch.rva);
        Selection group;
        if (!group.collect(table)) continue;
        auto pages=table.case_pages.size()+1;
        if (pages>rows.size()-pos) continue;
        bool valid=true;
        for (Position k=1;k<pages;++k) {
            const auto &r=rows[pos+k];
            if (r.kind!=Kind::SwitchPage || r.rva!=dispatch.rva || r.first_case!=table.case_pages[k-1])
                valid=false;
        }
        if (!valid) continue;
        // A direct slot can skip the assignment and enter the join itself.
        std::optional<U32> empty;
        unsigned actions=0;
        for (unsigned j=0;j<group.count;++j) {
            auto &arm=group.arms[j];
            const auto ip=labels.find(arm.target);
            if (ip==labels.end() || ip->second+1>=rows.size()) {valid=false; break;}
            const auto start=ip->second;
            const auto &op=rows[start+1];
            if (op.rva!=arm.target || !register_update(op,false) || op.op->incoming!=arm.matches) {
                if (empty) {valid=false;break;}
                empty=arm.target;
                continue;
            }
            const auto common=continuation(code,op,arm);
            if (!common || *common==dispatch.rva || (actions && *common!=group.join) ||
                dispatch.indented!=op.indented || rows[start].indented!=op.indented ||
                code.transfers.contains(arm.target)) {valid=false;break;}
            arm.input=start+1;
            auto end=arm.input+1;
            if (arm.branch) {
                if (end>=rows.size() || rows[end].rva!=arm.tail || rows[end].op!=arm.branch ||
                    rows[end].kind!=Kind::Statement || rows[end].indented!=op.indented) {valid=false;break;}
                ++end;
            } else {
                // continuation() has already verified the physical NOP
                // run and excluded lateral entries. Keep its comment at
                // the original location, ahead of the shared join label.
                while (end<rows.size() && rows[end].kind==Kind::Text &&
                       rows[end].rva<*common && rows[end].rva>arm.target &&
                       (rows[end].text=="nop" || rows[end].text.find(" NOPs, ")!=std::string::npos)) ++end;
                if (end>=rows.size() || rows[end].rva!=*common) {valid=false;break;}
            }
            if (!skip.empty()) for (auto k=start;k<end;++k) if (skip[k]) valid=false;
            group.join=*common;
            ++actions;
        }
        if (!valid || actions<2 || (empty && *empty!=group.join) ||
            !labels.contains(group.join) || rows[labels.at(group.join)].indented!=dispatch.indented) continue;
        if (skip.empty()) skip.resize(rows.size());
        for (unsigned j=0;j<group.count;++j) {
            const auto &arm=group.arms[j];
            if (arm.target==group.join) continue;
            skip[arm.input-1]=skip[arm.input]=true;
            if (arm.branch) skip[arm.input+1]=true;
        }
        plans.push_back({pos,pages,std::move(group)});
    }
    if (plans.empty()) return;
    auto &result=body.ordered_rows;
    result.reserve(rows.size());
    Position plan=0;
    for (Position i=0;i<rows.size();++i) {
        if (skip[i]) continue;
        const auto &r=rows[i];
        if (plan==plans.size() || plans[plan].pos!=i) {
            result.push_back(r);
            continue;
        }
        const auto &item=plans[plan++];
        const auto &group=item.selection;
        const auto &table=code.switches.at(r.rva);
        auto emit=[&](std::string t){
            result.push_back({.rva=r.rva,.kind=Kind::Text,.indented=r.indented,.op=nullptr,.text=std::move(t)});
        };
        emit("switch ("+table.selector+" at +0x"+hex_rva(table.compare)+") {");
        for (unsigned j=0;j<group.count;++j) {
            const auto &arm=group.arms[j];
            auto key=arm.matches==1 ? arm.keys : "["+arm.keys+"]";
            key+=":+0x"+hex_rva(arm.target);
            const auto depth=static_cast<std::uint8_t>(r.indented+1);
            if (arm.target==group.join) {
                result.push_back({.rva=r.rva,.kind=Kind::Text,.indented=depth,.op=nullptr,.text=std::move(key)});
                continue;
            }
            const auto &op=rows[arm.input];
            auto action=full_case_operation(image,code,body,op);
            BodyRow line{.rva=arm.target,.kind=Kind::CaseUpdate,.indented=depth,.op=op.op,
                         .text=key+" => "+action};
            line.case_jump=arm.tail;
            result.push_back(std::move(line));
        }
        i+=item.pages-1;
        auto next=i+1;
        while (next<rows.size() && skip[next]) ++next;
        std::string close=table.otherwise ? "default:+0x"+hex_rva(*table.otherwise)+" }" : "}";
        if (next!=labels.at(group.join)) close+=" goto L"+hex_rva(group.join)+";";
        emit(std::move(close));
    }
}
} // namespace dfa::native
