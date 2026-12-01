#include "native_xref_flow.hpp"
#include "native_xref_decode.hpp"
#include "native_xref_index.hpp"

namespace dfa::native::xref {
void TransferFlow::branch(std::uint32_t source,std::uint32_t target) {
    if (storage_failed) return;
    auto &page=pages[target>>16];
    page.version=version;
    const auto edge=(std::uint64_t(target)<<32)|source;
    page.sorted &= page.edges.empty() || page.edges.back()<=edge;
    page.edges.push_back(edge);
    if (++count==(1u<<20) && !spill()) {
        storage_failed=true;
        for (auto &p:pages) std::vector<std::uint64_t>().swap(p.edges);
        runs.clear();
    }
}
bool TransferFlow::spill() {
    std::unique_ptr<std::FILE,decltype(&std::fclose)> file(open_scratch_file(),&std::fclose);
    if (!file) return false;
    Run run;
    run.offsets.reserve(pages.size()+1);
    std::uint32_t offset=0;
    for (auto &page:pages) {
        run.offsets.push_back(offset);
        if (page.edges.empty()) continue;
        if (!page.sorted) std::sort(page.edges.begin(),page.edges.end());
        if (std::fwrite(page.edges.data(),sizeof(std::uint64_t),page.edges.size(),file.get())!=page.edges.size())
            return false;
        offset+=static_cast<std::uint32_t>(page.edges.size());
        std::vector<std::uint64_t>().swap(page.edges);
        page.sorted=true;
    }
    run.offsets.push_back(offset);
    if (!run.mapping.map_written(file.get(),count*sizeof(std::uint64_t))) return false;
    runs.push_back(std::move(run));
    count=0;
    return true;
}
bool TransferFlow::predecessors(std::uint32_t ip,const std::function<void(std::uint32_t)> &visit) {
    auto &page=pages[ip>>16];
    if (!page.sorted) {
        std::sort(page.edges.begin(),page.edges.end());
        page.sorted=true;
    }
    unsigned count=0;
    auto read=[&](std::span<const std::uint64_t> edges) {
        auto it=std::lower_bound(edges.begin(),edges.end(),std::uint64_t(ip)<<32);
        for (;it!=edges.end() && (*it>>32)==ip;++it) {
            if (++count>64) return false;
            visit(static_cast<std::uint32_t>(*it));
        }
        return true;
    };
    if (!read(page.edges)) return false;
    for (const auto &run:runs) {
        const auto page_index=ip>>16;
        const auto begin=run.offsets[page_index],end=run.offsets[page_index+1];
        if (begin!=end && !read({reinterpret_cast<const std::uint64_t *>(run.mapping.bytes().data())+begin,end-begin})) return false;
    }
    return true;
}
namespace {
int gpr(ZydisRegister reg) {
    const auto full=ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,reg);
    return ZydisRegisterGetClass(full)==ZYDIS_REGCLASS_GPR64 ? ZydisRegisterGetId(full) : -1;
}
bool stack_operand(const ZydisDecodedOperand &v,const ZydisDecodedInstruction &ins) {
    return frame_slot(v,ins.address_width) && (v.size==64 || v.size==32);
}
struct State {
    std::uint32_t ip;
    PointerSource source;
    std::uint8_t condition=16; // x86 condition code, or 16 for any flags
    bool operator==(const State &) const = default;
};
constexpr std::array<ZyanU32,8> condition_flags{ZYDIS_CPUFLAG_OF,ZYDIS_CPUFLAG_CF,ZYDIS_CPUFLAG_ZF,
    ZYDIS_CPUFLAG_CF|ZYDIS_CPUFLAG_ZF,ZYDIS_CPUFLAG_SF,ZYDIS_CPUFLAG_PF,ZYDIS_CPUFLAG_SF|ZYDIS_CPUFLAG_OF,
    ZYDIS_CPUFLAG_SF|ZYDIS_CPUFLAG_OF|ZYDIS_CPUFLAG_ZF};
bool matching_branch(const ZydisDecodedInstruction &ins,std::uint8_t cc) {
    return ins.meta.category==ZYDIS_CATEGORY_COND_BR && ins.raw.imm[0].is_relative &&
        ((ins.opcode_map==ZYDIS_OPCODE_MAP_DEFAULT && (ins.opcode&0xf0)==0x70) ||
         (ins.opcode_map==ZYDIS_OPCODE_MAP_0F && (ins.opcode&0xf0)==0x80)) && ((ins.opcode^cc)&14)==0;
}
} // namespace

// All incoming paths must agree before using a guard to exclude targets.
bool TransferFlow::incoming(const Image &image,std::uint32_t &ip,bool &taken,ZydisDecodedInstruction &ins,
                           ZydisDecodedOperand *ops,const Previous &previous,TransferTargets &out,bool one_path) {
    out.depends_on(ip);
    if (roots.word(ip)&(UINT64_C(1)<<(ip%64))) {
        if (!one_path) return false;
        out.complete=false;
    }
    std::uint32_t source=0;
    unsigned count=0;
    taken=false;
    if (auto len=previous(ip)) {
        source=ip-len;
        if (intel_decoder().read(image.at(source,true),ins,ops) && ins.length==len &&
            ins.meta.category!=ZYDIS_CATEGORY_UNCOND_BR && ins.meta.category!=ZYDIS_CATEGORY_RET &&
            ins.meta.category!=ZYDIS_CATEGORY_SYSRET && !undefined_opcode(ins.mnemonic) &&
            ins.mnemonic!=ZYDIS_MNEMONIC_INT3 && ins.mnemonic!=ZYDIS_MNEMONIC_HLT) ++count;
    }
    if (!predecessors(ip,[&](auto addr){if (!count++) {source=addr; taken=true;}})) out.complete=false;
    if (count>1) {
        if (!one_path) return false;
        out.complete=false;
    }
    if (!count || (taken && !intel_decoder().read(image.at(source,true),ins,ops))) return false;
    ip=source;
    out.depends_on(ip);
    return true;
}

// Follow MOV copies backwards to the base address and to the register used
// in the unsigned range check. A 32-bit CMP bounds a 64-bit address index
// only when the code actually zero-extends the selected value.
bool TransferFlow::pointer_table(const Image &image,FilePointers &slots,std::uint32_t ip,
                                const ZydisDecodedOperand &memory,const Previous &previous,TransferTargets &out) {
    int base=gpr(memory.mem.base),index=gpr(memory.mem.index);
    std::optional<std::uint32_t> table;
    unsigned count=0;
    bool low=false,need_cmp=false,inclusive=false;
    for (unsigned n=0;n<32 && (!table || !count);++n) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        bool taken;
        if (!incoming(image,ip,taken,ins,ops,previous,out,true)) return false;
        const auto m=ins.mnemonic;
        if (need_cmp) {
            if (m!=ZYDIS_MNEMONIC_CMP || ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr(ops[0].reg.value)!=index ||
                (ops[0].size!=64 && !(low && ops[0].size==32)) || ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
                ops[1].imm.value.u>256) return false;
            count=static_cast<unsigned>(ops[1].imm.value.u)+inclusive;
            if (!count || count>256) return false;
            need_cmp=false;
            continue;
        }
        if (ins.meta.category==ZYDIS_CATEGORY_COND_BR) {
            if (count || !ins.raw.imm[0].is_relative) return false;
            inclusive=(m==ZYDIS_MNEMONIC_JBE && taken) || (m==ZYDIS_MNEMONIC_JNBE && !taken);
            if (!inclusive && !((m==ZYDIS_MNEMONIC_JB && taken) || (m==ZYDIS_MNEMONIC_JNB && !taken))) return false;
            need_cmp=true;
            continue;
        }
        if (m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_ENDBR64 ||
            (m==ZYDIS_MNEMONIC_JMP && ins.raw.imm[0].is_relative)) continue;
        if ((m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_LEA) || ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER)
            return false;
        const auto dst=gpr(ops[0].reg.value);
        const bool copy=ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && gpr(ops[1].reg.value)>=0 && m==ZYDIS_MNEMONIC_MOV;
        if (!table && dst==base) {
            if (ops[0].size!=64) return false;
            if (copy) base=gpr(ops[1].reg.value);
            else if (m==ZYDIS_MNEMONIC_LEA) {
                table=static_address(image,ip,ins,ops[1]);
                if (!table) return false;
            } else return false;
        }
        if (!count && dst==index) {
            if (!copy || ops[0].size<32) return false;
            low |= ops[0].size==32;
            index=gpr(ops[1].reg.value);
        }
    }
    if (!table || !count) return false;
    const auto first=std::int64_t(*table)+memory.mem.disp.value;
    if (first<0 || first+8*count>image.pe.image_size) return false;
    for (unsigned i=0;i<count;++i) {
        const auto target=slots.get(static_cast<std::uint32_t>(first+8*i));
        if (!target) out.complete=false;
        else if (std::find(out.values.begin(),out.values.end(),*target)==out.values.end()) out.values.push_back(*target);
    }
    return true;
}

// A dominating Jcc can rule out one CMOV arm until an intervening instruction
// changes a flag that CMOV reads.
std::optional<bool> TransferFlow::condition(const Image &image,std::uint32_t ip,std::uint8_t cc,
        const Previous &previous,TransferTargets &out) {
    const auto needed=condition_flags[cc/2];
    for (unsigned n=0;n<32;++n) {
        bool taken;
        ZydisDecodedInstruction ins;
        if (!incoming(image,ip,taken,ins,nullptr,previous,out)) return {};
        if (matching_branch(ins,cc)) return taken!=bool((ins.opcode^cc)&1);
        if (ins.meta.category==ZYDIS_CATEGORY_CALL || ins.meta.category==ZYDIS_CATEGORY_SYSCALL ||
            ins.meta.category==ZYDIS_CATEGORY_INTERRUPT) return {};
        if (ins.cpu_flags) {
            const auto &f=*ins.cpu_flags;
            if ((f.modified|f.set_0|f.set_1|f.undefined)&needed) return {};
        }
    }
    out.complete=false;
    return {};
}

TransferTargets TransferFlow::resolve(const Image &image,FilePointers &slots,std::uint32_t site,PointerSource input,
                                     const std::function<unsigned(std::uint32_t)> &previous) {
    constexpr unsigned budget=192;
    std::array<State,budget> states;
    unsigned size=1;
    states[0]={site,input};
    TransferTargets out;
    if (storage_failed) {
        out.complete=false;
        out.depends_on(site);
        return out;
    }
    if (input.table) {
        out.depends_on(site);
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!intel_decoder().read(image.at(site,true),ins,ops) || !indexed_pointer(ins,ops[0]) ||
            !pointer_table(image,slots,site,ops[0],previous,out) || out.values.empty()) out.complete=false;
        return out;
    }
    auto enqueue=[&](std::uint32_t ip,PointerSource source,std::uint8_t cc) {
        State state{ip,source,cc};
        if (std::find(states.begin(),states.begin()+size,state)!=states.begin()+size) return;
        if (size==states.size()) out.complete=false;
        else states[size++]=state;
    };
    auto record=[&](std::optional<std::uint32_t> target,bool low) {
        if (!target || (low && image.pe.image_base+*target>UINT32_MAX) || image.at(*target,true).empty()) {
            out.complete=false;
            return;
        }
        if (std::find(out.values.begin(),out.values.end(),*target)==out.values.end()) out.values.push_back(*target);
    };
    for (unsigned cursor=0;cursor<size;++cursor) {
        const auto [at,wanted,required]=states[cursor];
        out.depends_on(at);
        if (roots.word(at)&(UINT64_C(1)<<(at%64))) out.complete=false;
        bool found=false;
        auto step=[&](std::uint32_t ip,bool fallthrough) {
            const auto bytes=image.at(ip,true);
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT];
            if (bytes.empty() || !ZYAN_SUCCESS(ZydisDecoderDecodeFull(&intel_decoder().decoder,bytes.data(),bytes.size(),&ins,ops))) {
                out.complete=false; return;
            }
            const auto m=ins.mnemonic;
            const auto cat=ins.meta.category;
            if (fallthrough && (ip+ins.length!=at || cat==ZYDIS_CATEGORY_UNCOND_BR || cat==ZYDIS_CATEGORY_RET ||
                cat==ZYDIS_CATEGORY_SYSRET || undefined_opcode(m) || m==ZYDIS_MNEMONIC_INT3 || m==ZYDIS_MNEMONIC_HLT)) return;
            found=true;
            auto cc=required;
            if (cc<16 && matching_branch(ins,cc) && fallthrough!=bool((ins.opcode^cc)&1)) return;
            if (cc<16 && ins.cpu_flags) {
                const auto &f=*ins.cpu_flags;
                if ((f.modified|f.set_0|f.set_1|f.undefined)&condition_flags[cc/2]) cc=16;
            }
            if (cat==ZYDIS_CATEGORY_CALL) cc=16;
            auto push=[&](std::uint32_t where,PointerSource key){enqueue(where,key,cc);};
            auto accept=[&](std::optional<std::uint32_t> value,bool low) {
                if (cc>=16 || condition(image,ip,cc,previous,out).value_or(true)) record(value,low);
            };
            if (cat==ZYDIS_CATEGORY_CALL && !wanted.stack && ins.raw.imm[0].is_relative &&
                direct_call_preserves(image,ip,ins,ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,static_cast<ZyanU8>(wanted.reg)))) {
                push(ip,wanted);
                return;
            }
            if (cat==ZYDIS_CATEGORY_CALL || cat==ZYDIS_CATEGORY_INTERRUPT || cat==ZYDIS_CATEGORY_SYSCALL ||
                cat==ZYDIS_CATEGORY_SYSTEM || cat==ZYDIS_CATEGORY_SYSRET || cat==ZYDIS_CATEGORY_RET) {
                out.complete=false; return;
            }
            auto source=[&](const ZydisDecodedOperand &v,bool low) {
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr(v.reg.value)>=0 && v.size>=32)
                    push(ip,{gpr(v.reg.value),false,low || v.size==32});
                else if (v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
                    accept(image.from_va(low ? static_cast<std::uint32_t>(v.imm.value.u) : v.imm.value.u),false);
                else if (stack_operand(v,ins)) push(ip,{gpr(v.mem.base),true,low || v.size==32,v.mem.disp.value});
                else if (!low && cc>=16 && indexed_pointer(ins,v)) {
                    if (!pointer_table(image,slots,ip,v,previous,out)) out.complete=false;
                }
                else if (auto slot=static_address(image,ip,ins,v); slot && v.size==64) accept(slots.get(*slot),low);
                else out.complete=false;
            };
            if (wanted.stack) {
                if ((m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_ADD) && ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    gpr(ops[0].reg.value)==wanted.reg && ops[0].size==64 && ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                    auto key=wanted;
                    const auto delta=ops[1].imm.value.s;
                    if (key.offset<INT32_MIN || key.offset>INT32_MAX) {out.complete=false;return;}
                    key.offset+=m==ZYDIS_MNEMONIC_SUB ? -delta : delta;
                    push(ip,key); return;
                }
                for (unsigned i=0;i<ins.operand_count;++i) {
                    const auto &v=ops[i];
                    if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                    if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr(v.reg.value)==wanted.reg) {out.complete=false;return;}
                    if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM) continue;
                    if (!frame_slot(v,ins.address_width) || gpr(v.mem.base)!=wanted.reg) {
                        if (static_address(image,ip,ins,v)) continue;
                        out.complete=false; return;
                    }
                    const auto offset=v.mem.disp.value;
                    const auto width=wanted.low ? 4 : 8;
                    if (offset>=wanted.offset+width || offset+v.size/8<=wanted.offset) continue;
                    if (!i && offset==wanted.offset && m==ZYDIS_MNEMONIC_MOV && v.size>=width*8) source(ops[1],wanted.low);
                    else out.complete=false;
                    return;
                }
                push(ip,wanted); return;
            }
            for (unsigned i=0;i<ins.operand_count;++i) {
                const auto &v=ops[i];
                if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr(v.reg.value)!=wanted.reg ||
                    !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                if (i || v.size<32) {out.complete=false;return;}
                const bool low=wanted.low || v.size==32;
                if (cat==ZYDIS_CATEGORY_CMOV) {
                    auto old=wanted; old.low=low;
                    const auto code=static_cast<std::uint8_t>(ins.opcode&15);
                    auto selected=condition(image,ip,code,previous,out);
                    if (cc<16 && (cc>>1)==(code>>1)) {
                        if (selected && *selected!=(cc==code)) return;
                        selected=cc==code;
                    }
                    if (!selected || !*selected) enqueue(ip,old,code^1);
                    if (!selected || *selected) { cc=code; source(ops[1],low); }
                } else if (m==ZYDIS_MNEMONIC_MOV) source(ops[1],low);
                else if (m==ZYDIS_MNEMONIC_LEA) accept(static_address(image,ip,ins,ops[1]),low);
                else out.complete=false;
                return;
            }
            push(ip,wanted);
        };
        const auto len=previous(at);
        if (len) step(at-len,true);
        if (!predecessors(at,[&](auto ip){step(ip,false);})) out.complete=false;
        if (!found) out.complete=false;
    }
    out.complete &= !out.values.empty();
    return out;
}
} // namespace dfa::native::xref
