#include "native_function.hpp"
#include <algorithm>

namespace dfa::native {
namespace {
using U32=std::uint32_t;
using Reg=ZydisRegister;
using It=decltype(FunctionCode::ops)::const_iterator;
constexpr auto special=ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_BND|ZYDIS_ATTRIB_HAS_NOTRACK|
                       ZYDIS_ATTRIB_HAS_REP|ZYDIS_ATTRIB_HAS_REPE|ZYDIS_ATTRIB_HAS_REPNE;
struct Retry {
    U32 compare,body,cold,call=0;
    unsigned pointers=0;
    bool compact=true;
    std::array<Reg,16> saved{};
    unsigned count=0;
};

bool reg(const ZydisDecodedOperand &v,Reg r) {
    return v.type==ZYDIS_OPERAND_TYPE_REGISTER && v.reg.value==r;
}
bool address(const ZydisDecodedOperand &v,Reg r,Reg segment) {
    return v.type==ZYDIS_OPERAND_TYPE_MEMORY && v.mem.base==r && v.mem.segment==segment &&
           v.mem.index==ZYDIS_REGISTER_NONE;
}

// The ordinary Go small-frame check compares SP with g.stackguard.
// A larger frame first computes the candidate SP in a scratch register.
// Keep unusual or split checks intact.
std::optional<Retry> guard(const FunctionCode &code) {
    auto it=code.ops.begin();
    auto lhs=ZYDIS_REGISTER_RSP;
    const auto &head=it->second;
    if (head.ins.mnemonic==ZYDIS_MNEMONIC_LEA) {
        if (head.ins.operand_count_visible!=2 || head.ins.address_width!=64 || (head.ins.attributes&special) ||
            !reg(head.ops[0],ZYDIS_REGISTER_R12) || !address(head.ops[1],ZYDIS_REGISTER_RSP,ZYDIS_REGISTER_SS) ||
            head.ops[1].mem.disp.value>=0) return {};
        lhs=ZYDIS_REGISTER_R12;
        ++it;
        if (it->second.incoming || it->first!=code.ops.begin()->first+head.ins.length) return {};
    }
    const auto &[pc,cmp]=*it++;
    if (cmp.ins.mnemonic!=ZYDIS_MNEMONIC_CMP || cmp.ins.address_width!=64 ||
        cmp.ins.operand_count_visible!=2 || (cmp.ins.attributes&special) ||
        !reg(cmp.ops[0],lhs) || !address(cmp.ops[1],ZYDIS_REGISTER_R14,ZYDIS_REGISTER_DS) ||
        cmp.ops[1].size!=64 || cmp.ops[1].mem.disp.value!=16) return {};
    const auto &[ip,branch]=*it;
    if (branch.ins.mnemonic!=ZYDIS_MNEMONIC_JBE || (branch.ins.attributes&special) ||
        !branch.direct || !branch.destination || branch.destination->incoming!=1 ||
        branch.incoming || ip!=pc+cmp.ins.length || *branch.direct<=ip+branch.ins.length) return {};
    return Retry{pc,ip+branch.ins.length,*branch.direct};
}

struct Save { Reg reg; unsigned bits; std::int64_t offset; };
bool paired(const Image &image,const FunctionCode &code,It first,It last,Retry &retry) {
    std::array<Save,16> slots;
    unsigned used=0,restored=0;
    U32 next=first->first;
    for (auto it=first;it!=last;++it) {
        const auto &[ip,op]=*it;
        const auto &ins=op.ins;
        if (ip!=next || (it!=first && op.incoming) || (ins.attributes&special) || op.no_return) return false;
        next+=ins.length;
        const auto m=ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_NOP) continue;
        if (m==ZYDIS_MNEMONIC_CALL) {
            if (retry.call || !op.direct || op.destination || ins.operand_width!=64 ||
                ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || !ins.raw.imm[0].is_relative ||
                !image.go_code(*op.direct)) return false;
            const auto name=image.display_name(*op.direct);
            if (name!="runtime.morestack_noctxt" && name!="runtime.morestack_noctxt.abi0" &&
                name!="runtime.morestack" && name!="runtime.morestack.abi0") return false;
            retry.call=ip;
            continue;
        }
        if (ins.operand_count_visible!=2 || ins.address_width!=64 ||
            (m!=ZYDIS_MNEMONIC_MOV && !(m==ZYDIS_MNEMONIC_MOVZX && retry.call))) return false;
        const auto &mem=op.ops[retry.call ? 1 : 0],&value=op.ops[retry.call ? 0 : 1];
        if (!address(mem,ZYDIS_REGISTER_RSP,ZYDIS_REGISTER_SS) || mem.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
            value.type!=ZYDIS_OPERAND_TYPE_REGISTER || !mem.size || (value.reg.value>=ZYDIS_REGISTER_AH && value.reg.value<=ZYDIS_REGISTER_BH) ||
            mem.size>64 || mem.size%8) return false;
        const auto offset=mem.mem.disp.value;
        const auto r=ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,value.reg.value);
        if (r<ZYDIS_REGISTER_RAX || r>ZYDIS_REGISTER_R15 || r==ZYDIS_REGISTER_RSP ||
            r==ZYDIS_REGISTER_RBP || r==ZYDIS_REGISTER_R14 || offset<8 || offset>4096) return false;
        const unsigned bit=1u<<(r-ZYDIS_REGISTER_RAX);
        if (!retry.call) {
            if (used&bit || retry.count==slots.size() || (retry.count &&
                offset<slots[retry.count-1].offset+slots[retry.count-1].bits/8)) return false;
            used|=bit;
            slots[retry.count]={r,mem.size,offset};
            if (mem.size==64) retry.pointers|=bit;
            if (mem.size!=64 || offset!=8*(retry.count+1)) retry.compact=false;
            retry.saved[retry.count++]=r;
        } else {
            if (restored>=retry.count) return false;
            const auto &save=slots[restored++];
            if (save.offset!=offset || save.reg!=r || save.bits!=mem.size) return false;
        }
    }
    return retry.call && retry.count==restored && next==last->first;
}

std::optional<Retry> split_stack(const Image &image,const FunctionCode &code) {
    if (!code.back_edge || !code.bound || code.fragment || code.overlap || code.inferred ||
        code.ops.size()<5 || !code.partial.empty() || !code.switches.empty() || !code.jumps.empty() ||
        code.ops.begin()->second.incoming!=1 || image.project) return {};
    if (!image.go_code(code.ops.begin()->first)) return {};
    auto retry=guard(code);
    if (!retry) return {};
    const auto first=code.ops.find(retry->cold),last=std::prev(code.ops.end());
    if (first==code.ops.end() || first==last || last->first-first->first>256 ||
        last->second.ins.mnemonic!=ZYDIS_MNEMONIC_JMP || !last->second.destination ||
        last->second.direct!=code.ops.begin()->first || last->second.incoming ||
        (last->second.ins.attributes&special) || last->first+last->second.ins.length!=*code.bound) return {};
    // A fall-through into the spill sequence would supply different
    // register values on the retry. A function name alone cannot rule it out.
    const auto &prior=std::prev(first)->second;
    if (!prior.no_return && prior.ins.meta.category!=ZYDIS_CATEGORY_UNCOND_BR &&
        !terminal_instruction(prior.ins,image.pe.subsystem)) return {};
    if (!paired(image,code,first,last,*retry)) return {};
    return retry;
}
} // namespace

std::optional<unsigned> go_retry_inputs(const Image &image,const FunctionCode &code) {
    if (auto retry=split_stack(image,code)) return retry->pointers;
    return {};
}

// Render the stack check in place, with a single compact description
// of its out-of-line arm. The normal path stays in physical order.
// Keep all rows and indentation intact for decompile and raw paging.
void compact_go_stack(const Image &image,const FunctionCode &code,FunctionBody &body) {
    if (!code.transfers.empty()) return;
    const auto retry=split_stack(image,code);
    if (!retry || !retry->compact) return;
    auto &index=body.compact_rows;
    const auto size=index.empty() ? body.rows.size() : index.size();
    auto id=[&](std::size_t i){return index.empty() ? i : index[i];};
    auto row=[&](std::size_t i)->const BodyRow& {return body.compact_at(id(i));};
    const auto entry=code.ops.begin()->first;
    const bool scratch=retry->compare!=entry;
    const auto label="L"+hex_rva(entry);
    if (!size || row(0).kind!=BodyRowKind::Text || row(0).text!=label+":") return;
    std::size_t start=1;
    if (scratch) {
        if (start==size || row(start).op!=&code.ops.begin()->second || row(start).rva!=entry) return;
        ++start;
    }
    auto hot=start;
    if (hot<size && row(hot).op==&code.ops.at(retry->compare)) ++hot;
    if (hot>=size) return;
    const auto &branch=row(hot++);
    if (!branch.conditional() || branch.op->direct!=retry->cold || branch.has_action() ||
        branch.op->inline_guard || branch.indented ||
        (branch.region!=RegionForm::None && branch.region!=RegionForm::If)) return;
    const bool enclosed=branch.region==RegionForm::If || branch.op->guard;
    auto stop=hot;
    for (;stop<size;++stop) {
        const auto &r=row(stop);
        if (r.rva<retry->body) return;
        if (r.rva>=retry->cold && !(r.rva==retry->cold && r.indented && r.kind==BodyRowKind::Text &&
                                  r.text=="}")) break;
        if (enclosed && !r.indented) return;
    }
    if (stop==hot || stop==size || row(stop).rva!=retry->cold) return;
    if (enclosed && (row(stop).kind!=BodyRowKind::Text || row(stop).text!="}" || row(stop).indented)) return;
    for (auto i=stop;i<size;++i) if (row(i).rva<retry->cold) return;

    // Keep the spill details at their original address, out of the first
    // page of a long function. Both destinations remain directly usable.
    const auto slow="L"+hex_rva(retry->cold);
    auto test=scratch ? std::string("if (u64(r12)") : label+": if (u64(rsp)";
    test+=" <= [r14+16]) goto "+slow;
    auto text=slow+": ";
    if (retry->count) {
        text+="save ";
        for (unsigned i=0;i<retry->count;++i) {
            if (i) text+=',';
            text+=ZydisRegisterGetString(retry->saved[i]);
        }
        text+=" @rsp+8; ";
    }
    text+="call "+image.compact_callee(*code.ops.at(retry->call).direct)+"; ";
    if (retry->count) text+="restore; ";
    text+="goto "+label;

    std::vector<std::size_t> order;
    order.reserve(stop-hot+start+2);
    if (scratch) for (std::size_t i=0;i<start;++i) order.push_back(id(i));
    order.push_back(body.rows.size()+body.alternatives.size());
    body.alternatives.push_back({.rva=retry->compare,.kind=BodyRowKind::Text,.op=nullptr,.text=std::move(test)});
    for (auto i=hot;i<stop;++i) order.push_back(id(i));
    order.push_back(body.rows.size()+body.alternatives.size());
    body.alternatives.push_back({.rva=retry->cold,.kind=BodyRowKind::Text,.op=nullptr,.text=std::move(text)});
    index=std::move(order);
    body.dedent=enclosed;
    body.prefer_assembly=false;
}
} // namespace dfa::native
