#include "native_function.hpp"
#include "native_use.hpp"
#include <algorithm>
#include <array>

namespace dfa::native {
namespace {
using Reg=ZydisRegister;
using Word=std::uint32_t;
using Op=decltype(FunctionCode::ops)::const_iterator;
using Kind=BodyRowKind;

bool plain(const FunctionOp &op) {
    return !op.names && !op.non_branch_entry && !op.remote_label && !op.indirect_entry &&
        !op.loop_head && !op.loop_latch && !op.no_return &&
        op.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
        !(op.ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT|
                             ZYDIS_ATTRIB_HAS_REP|ZYDIS_ATTRIB_HAS_REPNE|ZYDIS_ATTRIB_HAS_BND));
}
bool reg32(const ZydisDecodedOperand &v) {
    return v.type==ZYDIS_OPERAND_TYPE_REGISTER && v.size==32 &&
           gpr_number(v.reg.value)>=0 && v.reg.value!=ZYDIS_REGISTER_ESP;
}
bool literal(const ZydisDecodedOperand &v) {
    return v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !v.imm.is_relative;
}
bool direct(const FunctionOp &op) {
    return op.direct && op.destination && (op.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR ||
        op.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_SHORT) && op.ins.raw.imm[0].is_relative;
}

struct Cursor {
    Op pos,end;
    bool advance() {
        const auto expected=std::uint64_t(pos->first)+pos->second.ins.length;
        return ++pos!=end && pos->first==expected;
    }
};

// Compare the original key, or a temporary related to it by a translation
// modulo 2^32. Each JE consumes one distinct key. A terminal JNE exchanges
// the default arm and the last case. No jump table is implied.
struct Key {
    Reg input=ZYDIS_REGISTER_NONE, counter=ZYDIS_REGISTER_NONE;
    Word delta=0;
    bool changed=false;

    bool test(Cursor &c,Word &value) {
        const auto &first=c.pos->second;
        if (!plain(first) || first.incoming || !first.ins.operand_count_visible ||
            !reg32(first.ops[0])) return false;
        const auto dst=first.ops[0].reg.value;
        if (first.ins.mnemonic==ZYDIS_MNEMONIC_LEA) {
            const auto &addr=first.ops[1];
            if (changed || addr.type!=ZYDIS_OPERAND_TYPE_MEMORY || first.ins.address_width<32 ||
                addr.mem.index!=ZYDIS_REGISTER_NONE || gpr_number(addr.mem.base)<0 ||
                gpr_number(addr.mem.base)==4) return false;
            const auto base=static_cast<Reg>(ZYDIS_REGISTER_EAX+gpr_number(addr.mem.base));
            if (input!=ZYDIS_REGISTER_NONE && base!=input) return false;
            input=base;
            counter=dst;
            changed=true;
            delta=static_cast<Word>(addr.mem.disp.value);
            if (!c.advance()) return false;
        } else if (input==ZYDIS_REGISTER_NONE) input=counter=dst;

        const auto &a=c.pos->second;
        const auto &v=a.ops;
        if (a.incoming || !plain(a) || !a.ins.operand_count_visible ||
            !reg32(v[0]) || v[0].reg.value!=counter) return false;
        const auto m=a.ins.mnemonic;
        Word equal=0;
        switch (m) {
        case ZYDIS_MNEMONIC_CMP:
            if (!literal(v[1])) return false;
            equal=Word(v[1].imm.value.u);
            break;
        case ZYDIS_MNEMONIC_TEST:
            if (!reg32(v[1]) || v[1].reg.value!=counter) return false;
            break;
        case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB:
            if (!literal(v[1])) return false;
            delta+=m==ZYDIS_MNEMONIC_ADD ? Word(v[1].imm.value.u) : 0u-Word(v[1].imm.value.u);
            changed=true;
            break;
        case ZYDIS_MNEMONIC_DEC: case ZYDIS_MNEMONIC_INC:
            delta+=m==ZYDIS_MNEMONIC_INC ? 1u : UINT32_MAX;
            changed=true;
            break;
        default: return false;
        }
        value=equal-delta;
        if (!c.advance()) return false;
        const auto &edge=c.pos->second;
        return !edge.incoming && plain(edge) && direct(edge) && *edge.direct>c.pos->first &&
            (edge.ins.mnemonic==ZYDIS_MNEMONIC_JZ || edge.ins.mnemonic==ZYDIS_MNEMONIC_JNZ);
    }
};

std::string number(Word n) {
    if (n>INT32_MAX) return "-"+(n>=0u-99 ? std::to_string(0u-n) : "0x"+hex_rva(0u-n));
    return n<100 ? std::to_string(n) : "0x"+hex_rva(n);
}

struct Action {
    Reg dst=ZYDIS_REGISTER_NONE;
    bool reads=false;
    std::string text;

    bool read(const FunctionOp &op) {
        const auto &ins=op.ins;
        const auto &v=op.ops;
        if (!plain(op) || !ins.operand_count_visible || !reg32(v[0])) return false;
        dst=v[0].reg.value;
        const std::string name=ZydisRegisterGetString(dst);
        if (const auto n=direct_gpr_literal(ins,v)) {
            text=name+'='+number(Word(*n));
            return true;
        }
        const auto m=ins.mnemonic;
        if (ins.operand_count_visible==1) {
            reads=true;
            if (m==ZYDIS_MNEMONIC_NEG) text=name+"=-"+name;
            else if (m==ZYDIS_MNEMONIC_NOT) text=name+"=~"+name;
            else if (m==ZYDIS_MNEMONIC_INC) text=name+"++";
            else if (m==ZYDIS_MNEMONIC_DEC) text=name+"--";
            else return false;
            return true;
        }
        if (m==ZYDIS_MNEMONIC_IMUL) {
            if (ins.operand_count_visible!=3 || !reg32(v[1]) || v[1].reg.value!=dst || !literal(v[2])) return false;
            text=name+"*="+number(Word(v[2].imm.value.u));
            reads=true;
            return true;
        }
        if (ins.operand_count_visible!=2 || !literal(v[1])) return false;
        const auto n=Word(v[1].imm.value.u);
        if ((m==ZYDIS_MNEMONIC_OR && n==UINT32_MAX) || (m==ZYDIS_MNEMONIC_AND && n==0)) {
            text=name+'='+number(n);
            return true;
        }
        reads=true;
        switch (m) {
        case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: {
            const auto diff=m==ZYDIS_MNEMONIC_ADD ? n : 0u-n;
            text=name+(diff>INT32_MAX && diff!=0x80000000 ? "-="+number(0u-diff) : "+="+number(diff));
            break;
        }
        case ZYDIS_MNEMONIC_XOR: text=name+"^="+number(n);break;
        case ZYDIS_MNEMONIC_OR: text=name+"|="+number(n);break;
        case ZYDIS_MNEMONIC_AND: text=name+"&="+number(n);break;
        case ZYDIS_MNEMONIC_ROL: case ZYDIS_MNEMONIC_ROR:
            if (!(n&31)) return false;
            text=name+(m==ZYDIS_MNEMONIC_ROL ? "=rol32(" : "=ror32(")+name+','+std::to_string(n&31)+')';
            break;
        default: return false;
        }
        return true;
    }
};

struct Case {
    Word key,target;
    bool changed;
    unsigned arm=0;
};

struct Chain {
    // Only fold short, self-contained selections. This is a display budget,
    // independent of the cost and contents of any other function or page.
    std::array<Case,33> keys;
    std::array<Action,33> actions;
    unsigned count=0,used=0;
    Key selector;
    Word start,join=0;
    std::uint16_t size=0;

    bool guards(Cursor &c) {
        start=c.pos->first;
        while (count+1<keys.size()) {
            auto cursor=c;
            auto next=selector;
            Word value;
            if (!next.test(cursor,value)) break;
            const auto &edge=cursor.pos->second;
            for (unsigned n=0;n<count;++n)
                if (keys[n].key==value || keys[n].target<=cursor.pos->first) return false;
            if (!cursor.advance()) return false;
            selector=next;
            c=cursor;
            const bool last=edge.ins.mnemonic==ZYDIS_MNEMONIC_JNZ;
            keys[count++]={value,last ? c.pos->first : *edge.direct,selector.changed};
            if (last) {
                keys[count]={0,*edge.direct,selector.changed};
                return count>=4;
            }
        }
        keys[count]={0,c.pos->first,selector.changed};
        return count>=4;
    }

    bool read(const Image &image,const FunctionCode &code,Cursor c) {
        const auto begin=c.pos;
        if (!guards(c)) return false;
        Reg dst=ZYDIS_REGISTER_NONE;
        unsigned incoming=0;
        // The first arm is the fall-through. Its jump fixes the physical
        // end of the interval. Every instruction before that end must be
        // a guard, a case assignment, or its transfer to the shared join.
        do {
            if (used>=actions.size()) return false;
            const auto pc=c.pos->first;
            unsigned matched=0;
            auto &action=actions[used];
            if (!action.read(c.pos->second) || (dst!=ZYDIS_REGISTER_NONE && action.dst!=dst)) return false;
            dst=action.dst;
            for (unsigned j=0;j<=count;++j) if (keys[j].target==pc) {
                if (action.reads && dst==selector.counter && keys[j].changed) return false;
                keys[j].arm=used+1;
                ++matched;
            }
            if (!matched || matched!=c.pos->second.incoming+unsigned(!used) || !c.advance()) return false;
            ++used;
            if (join && c.pos->first==join) break;
            const auto &tail=c.pos->second;
            if (tail.ins.mnemonic!=ZYDIS_MNEMONIC_JMP || !plain(tail) || !direct(tail) ||
                tail.incoming || *tail.direct<=c.pos->first || (join && join!=*tail.direct)) return false;
            join=*tail.direct;
            ++incoming;
            if (!c.advance() || c.pos->first>join) return false;
        } while (c.pos->first<join);
        for (unsigned j=0;j<=count;++j) if (!keys[j].arm) {
            // A direct bypass must preserve the complete destination. In
            // particular, a 32-bit self-assignment would clear its high half.
            if (keys[j].target!=join || (dst==selector.counter && keys[j].changed)) return false;
            ++incoming;
        }
        const auto &next=c.pos->second;
        if (next.incoming!=incoming || next.non_branch_entry || next.indirect_entry || next.loop_head ||
            std::prev(c.pos)->second.live_flags_after || code.intersects_dispatch(start,join)) return false;
        if (selector.changed && selector.counter!=dst &&
            !dead_after_arm(image,code,join,selector.counter)) return false;
        size=static_cast<std::uint16_t>(std::distance(begin,c.pos));
        return true;
    }

    std::string format() const {
        std::string text="switch (";
        text+=ZydisRegisterGetString(selector.input);
        text+=") {";
        auto item=[&](unsigned n)->std::string_view {
            return keys[n].arm ? std::string_view(actions[keys[n].arm-1].text) : "pass";
        };
        std::array<bool,33> seen{};
        for (unsigned n=0;n<count;++n) {
            if (seen[n]) continue;
            auto labels=number(keys[n].key);
            bool group=false;
            for (unsigned k=n+1;k<count;++k) if (item(k)==item(n)) {
                group=seen[k]=true;
                labels+=','+number(keys[k].key);
            }
            text+=group ? '['+labels+"]:" : labels+':';
            text+=item(n);
            text+=", ";
        }
        text+="default:";
        text+=item(count);
        return text+'}';
    }
};
} // namespace

void compact_key_chains(const Image &image,const FunctionCode &code,FunctionBody &body) {
    const auto &ids=body.compact_rows;
    if (ids.size()<6 || code.ops.size()<12 || image.project || code.fragment || code.windowed ||
        !code.partial.empty() || code.overlap || body.split_entry || code.resume_rva ||
        !code.local_dispatch_closed() || !code.jumps.empty()) return;
    std::vector<std::size_t> result;
    std::vector<Word> positions;
    std::size_t copied=0;
    for (std::size_t i=0;i+5<ids.size();++i) {
        const auto &first=body.compact_at(ids[i]);
        if (first.indented || first.compact_label || !first.op ||
            (!first.conditional() && first.kind!=Kind::Statement)) continue;
        const auto begin=code.ops.find(first.rva);
        if (begin==code.ops.end()) continue;
        const auto m=begin->second.ins.mnemonic;
        if (m!=ZYDIS_MNEMONIC_CMP && m!=ZYDIS_MNEMONIC_TEST && m!=ZYDIS_MNEMONIC_LEA &&
            m!=ZYDIS_MNEMONIC_SUB && m!=ZYDIS_MNEMONIC_ADD &&
            m!=ZYDIS_MNEMONIC_DEC && m!=ZYDIS_MNEMONIC_INC) continue;
        // No allocation or additional decoding on ordinary straight-line code.
        {
            auto next=std::next(begin);
            if (m==ZYDIS_MNEMONIC_LEA && next!=code.ops.end()) ++next;
            if (next==code.ops.end() || next->second.ins.mnemonic!=ZYDIS_MNEMONIC_JZ) continue;
        }
        Chain chain;
        if (!chain.read(image,code,{begin,code.ops.end()})) continue;
        std::size_t after=i;
        for (;after<ids.size();++after) {
            const auto &row=body.compact_at(ids[after]);
            if (row.rva<chain.start || row.rva>=chain.join || row.projected_calls ||
                row.compact_exit() || row.late_preview || row.saved_input) break;
        }
        if (after<i+5 || after==ids.size()) continue;
        const auto &join=body.compact_at(ids[after]);
        if (join.rva!=chain.join || join.indented) continue;
        const bool own_label=join.kind==Kind::Text && join.text=="L"+hex_rva(chain.join)+":";
        if (join.kind==Kind::Text && !own_label) continue;
        // A scheduler can split layout islands. The private arms may not
        // appear anywhere else in this view, even after the continuation.
        if (positions.empty()) {
            positions.reserve(ids.size());
            for (auto id:ids) positions.push_back(body.compact_at(id).rva);
            std::sort(positions.begin(),positions.end());
        }
        const auto from=std::lower_bound(positions.begin(),positions.end(),chain.start);
        const auto to=std::lower_bound(from,positions.end(),chain.join);
        if (static_cast<std::size_t>(to-from)!=after-i) continue;
        if (result.empty()) result.reserve(ids.size());
        result.insert(result.end(),ids.begin()+copied,ids.begin()+i);
        BodyRow line{.rva=chain.start,.kind=Kind::Text,.op=nullptr,.text=chain.format()};
        if (body.track_sources) {
            body.include_source(line,body.rows.size()+body.alternatives.size());
            body.alternatives.push_back({.rva=chain.start,.kind=Kind::Statement,
                .compact_count=chain.size,.op=&begin->second,.text={}});
        }
        result.push_back(body.rows.size()+body.alternatives.size());
        body.alternatives.push_back(std::move(line));
        // This is the only compact occurrence of the private join label.
        if (!own_label) body.compact_at(ids[after]).compact_label=false;
        copied=after+unsigned(own_label);
        i=copied-1;
    }
    if (result.empty()) return;
    result.insert(result.end(),ids.begin()+copied,ids.end());
    body.compact_rows=std::move(result);
    const auto raw=[](const BodyRow &r){return r.kind==Kind::Assembly || r.short_assembly();};
    body.compact_assembly=std::ranges::any_of(body.compact_rows,[&](auto id) {
        const auto &r=body.compact_at(id);
        return raw(r) || (r.has_action() && raw(body.compact_at(r.inline_action-1)));
    });
}
} // namespace dfa::native
