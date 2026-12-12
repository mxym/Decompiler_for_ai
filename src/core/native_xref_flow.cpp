#include "native_xref_flow.hpp"
#include "native_xref_decode.hpp"
#include "native_xref_index.hpp"
#include <bit>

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
bool TransferFlow::available() {
    if (packing.valid()) {
        auto run=packing.get();
        if (run) runs.push_back(std::move(*run));
        else storage_failed=true;
    }
    return !storage_failed;
}
bool TransferFlow::spill() {
    if (!available()) return false;
    // Only one immutable run may be in flight. Keep the dependency versions
    // in the live graph while its previous edges are sorted and written.
    std::vector<Page> frozen(pages.size());
    for (std::size_t i=0;i<pages.size();++i) {
        frozen[i].edges.swap(pages[i].edges);
        frozen[i].sorted=pages[i].sorted;
        pages[i].sorted=true;
    }
    count=0;
    packing=std::async(std::launch::async | std::launch::deferred,pack,std::move(frozen));
    return true;
}
std::optional<TransferFlow::Run> TransferFlow::pack(std::vector<Page> pages) {
    std::unique_ptr<std::FILE,decltype(&std::fclose)> file(open_scratch_file(),&std::fclose);
    if (!file) return std::nullopt;
    Run run;
    run.offsets.reserve(pages.size()+1);
    std::uint32_t offset=0;
    for (auto &page:pages) {
        run.offsets.push_back(offset);
        if (page.edges.empty()) continue;
        if (!page.sorted) std::sort(page.edges.begin(),page.edges.end());
        if (std::fwrite(page.edges.data(),sizeof(std::uint64_t),page.edges.size(),file.get())!=page.edges.size())
            return std::nullopt;
        offset+=static_cast<std::uint32_t>(page.edges.size());
        std::vector<std::uint64_t>().swap(page.edges);
    }
    run.offsets.push_back(offset);
    if (!run.mapping.map_written(file.get(),offset*sizeof(std::uint64_t))) return std::nullopt;
    return run;
}
bool TransferFlow::predecessors(std::uint32_t ip,const std::function<void(std::uint32_t)> &visit) {
    // Every recorded branch destination is marked when it is enqueued. Most
    // intermediate instructions in a backward trace have only fall-through.
    if (!(entries.resident_word(ip).value_or(UINT64_MAX)&(UINT64_C(1)<<(ip%64)))) return true;
    if (!available()) return false;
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
    std::uint32_t flags=UINT32_MAX; // Feasible assignments to the five Jcc flags.
    bool operator==(const State &) const = default;
};
constexpr std::array<ZyanU32,5> flag_names{ZYDIS_CPUFLAG_CF,ZYDIS_CPUFLAG_PF,ZYDIS_CPUFLAG_ZF,ZYDIS_CPUFLAG_SF,ZYDIS_CPUFLAG_OF};
// Each bit represents one of the 32 assignments to CF, PF, ZF, SF, OF.
constexpr std::array<std::uint32_t,5> flag_sets{0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000};
constexpr auto cf=flag_sets[0], pf=flag_sets[1], zf=flag_sets[2], sf=flag_sets[3], of=flag_sets[4];
constexpr std::array<std::uint32_t,8> true_sets{of,cf,zf,cf|zf,sf,pf,sf^of,zf|(sf^of)};
std::uint32_t condition_set(unsigned cc) {
    const auto yes=true_sets[(cc&15)/2];
    return cc&1 ? ~yes : yes;
}
std::uint32_t flip(std::uint32_t states,unsigned flag) {
    const unsigned shift=1u<<flag;
    return ((states&flag_sets[flag])>>shift) | ((states&~flag_sets[flag])<<shift);
}
std::uint32_t forget(std::uint32_t states,ZyanU32 changed) {
    for (unsigned i=0;i<flag_names.size();++i)
        if (changed&flag_names[i]) states|=flip(states,i);
    return states;
}
std::uint64_t value_mask(unsigned width) { return width==64 ? UINT64_MAX : (UINT64_C(1)<<width)-1; }
bool high_byte(ZydisRegister reg) { return reg>=ZYDIS_REGISTER_AH && reg<=ZYDIS_REGISTER_BH; }
ZyanU32 result_flags(std::uint64_t value,std::uint64_t sign) {
    return (value==0 ? ZYDIS_CPUFLAG_ZF : 0) | (value&sign ? ZYDIS_CPUFLAG_SF : 0) |
           (std::popcount(static_cast<std::uint8_t>(value))%2==0 ? ZYDIS_CPUFLAG_PF : 0);
}
bool flag_branch(const ZydisDecodedInstruction &ins) {
    return ins.meta.category==ZYDIS_CATEGORY_COND_BR && ins.raw.imm[0].is_relative &&
        ((ins.opcode_map==ZYDIS_OPCODE_MAP_DEFAULT && (ins.opcode&0xf0)==0x70) ||
         (ins.opcode_map==ZYDIS_OPCODE_MAP_0F && (ins.opcode&0xf0)==0x80));
}

// Other guards can exclude individual records inside the upper bound.
struct IndexGuard {
    std::uint64_t operand;
    std::uint32_t conditions;
    unsigned width, stride;
    bool test, high;
    bool accepts(unsigned index,unsigned final_stride) const {
        const auto mask=value_mask(width), sign=UINT64_C(1)<<(width-1);
        const auto lhs=((std::uint64_t(index)*(final_stride/stride))>>(high ? 8 : 0)) & mask;
        const auto rhs=operand & mask;
        const auto value=test ? lhs & rhs : (lhs-rhs) & mask;
        auto flags=result_flags(value,sign);
        if (!test && lhs<rhs) flags|=ZYDIS_CPUFLAG_CF;
        if (!test && ((lhs^rhs)&(lhs^value)&sign)) flags|=ZYDIS_CPUFLAG_OF;
        unsigned state=0;
        for (unsigned i=0;i<flag_names.size();++i)
            if (flags & flag_names[i]) state|=1u<<i;
        return (conditions & (1u<<state))!=0;
    }
};

// For a bounded result of x*m+c (modulo the operand width), the low
// trailing-zero bits of m are fixed even if x has wrapped. Do not invert
// the shift by picking a single possible input. AND/OR fix individual bits.
struct FixedIndexBits {
    std::uint64_t mask=0, bits=0;
    void producer(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
        const auto m=ins.mnemonic;
        const auto width=ops[0].size;
        if (width!=32 && width!=64) return;
        std::uint64_t factor=1;
        const auto &v=ops[1];
        if (m==ZYDIS_MNEMONIC_LEA && v.mem.index!=ZYDIS_REGISTER_NONE &&
            (v.mem.base==v.mem.index || v.mem.base==ZYDIS_REGISTER_NONE)) {
            factor=v.mem.scale+(v.mem.base==v.mem.index);
            bits=static_cast<std::uint64_t>(v.mem.disp.value);
        } else if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && v.reg.value==ops[0].reg.value) {
            if (m==ZYDIS_MNEMONIC_ADD) factor=2;
            if (m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) factor=0;
        } else if (v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            if (m==ZYDIS_MNEMONIC_SHL) factor=UINT64_C(1)<<(v.imm.value.u & (width-1));
            if (m==ZYDIS_MNEMONIC_AND) mask=~v.imm.value.u;
            if (m==ZYDIS_MNEMONIC_OR) bits=mask=v.imm.value.u;
            if (m==ZYDIS_MNEMONIC_MOV) { mask=UINT64_MAX; bits=v.imm.value.u; }
        }
        if (m==ZYDIS_MNEMONIC_IMUL && ins.operand_count_visible==3 && ops[2].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
            factor=ops[2].imm.value.u;
        mask|=(factor & (0-factor))-1;
        mask&=value_mask(width);
        bits&=mask;
    }
};
} // namespace

// All incoming paths must agree before using a guard to exclude targets.
bool TransferPaths::incoming(const Image &image,std::uint32_t &ip,bool &taken,ZydisDecodedInstruction &ins,
                           ZydisDecodedOperand *ops,TransferTargets &out,bool one_path) const {
    out.depends_on(ip);
    if (root(ip)) {
        if (!one_path) return false;
        out.complete=false;
    }
    std::uint32_t source=0;
    unsigned count=0;
    taken=false;
    if (auto len=previous(ip)) {
        source=ip-len;
        if (intel_decoder().read(image.at(source,true),ins,ops) && ins.length==len &&
            ins.meta.category!=ZYDIS_CATEGORY_UNCOND_BR && !terminal_instruction(ins,image.pe.subsystem)) ++count;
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

// Recover literal scalar operands on a unique incoming path. Partial writes,
// implicit clobbers and independent entries stop the proof.
std::optional<std::uint64_t> TransferPaths::constant(const Image &image,std::uint32_t ip,
        const ZydisDecodedOperand &operand,TransferTargets &out) const {
    if (operand.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) return operand.imm.value.u;
    if (operand.type!=ZYDIS_OPERAND_TYPE_REGISTER || high_byte(operand.reg.value) || gpr(operand.reg.value)<0) return {};
    int reg=gpr(operand.reg.value);
    unsigned width=operand.size;
    for (unsigned n=0;n<16;++n) {
        bool taken;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!incoming(image,ip,taken,ins,v,out)) return {};
        const auto m=ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST ||
            ((ins.meta.category==ZYDIS_CATEGORY_COND_BR || m==ZYDIS_MNEMONIC_JMP) && ins.raw.imm[0].is_relative &&
             (m==ZYDIS_MNEMONIC_JMP || (ins.opcode_map==ZYDIS_OPCODE_MAP_0F && (ins.opcode&0xf0)==0x80) ||
              (ins.opcode_map==ZYDIS_OPCODE_MAP_DEFAULT && (ins.opcode&0xf0)==0x70)))) continue;
        if (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVZX && m!=ZYDIS_MNEMONIC_LEA &&
            m!=ZYDIS_MNEMONIC_XOR && m!=ZYDIS_MNEMONIC_SUB && m!=ZYDIS_MNEMONIC_AND &&
            m!=ZYDIS_MNEMONIC_ADD && m!=ZYDIS_MNEMONIC_OR) return {};
        if (v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr(v[0].reg.value)!=reg) continue;
        if (high_byte(v[0].reg.value) || (v[0].size<width && v[0].size!=32)) return {};
        width=std::min<unsigned>(width,v[0].size);
        if ((m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            v[0].reg.value==v[1].reg.value) return 0;
        if (m==ZYDIS_MNEMONIC_AND && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !v[1].imm.value.u) return 0;
        if (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVZX) return {};
        if (v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) return v[1].imm.value.u & value_mask(width);
        if (v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || high_byte(v[1].reg.value) || gpr(v[1].reg.value)<0) return {};
        reg=gpr(v[1].reg.value);
        width=std::min<unsigned>(width,v[1].size);
    }
    return {};
}

// Reconstruct base + index*stride + field. A 32-bit CMP bounds a 64-bit
// address index only when the code actually zero-extends the selected value.
bool TransferPaths::pointer_table(const Image &image,FilePointers &slots,std::uint32_t ip,
                                const ZydisDecodedOperand &memory,TransferTargets &out) const {
    int base=gpr(memory.mem.base),index=gpr(memory.mem.index);
    unsigned stride=index<0 ? 1 : memory.mem.scale;
    auto field=memory.mem.disp.value;
    std::optional<std::uint32_t> table;
    unsigned count=0;
    std::optional<std::uint64_t> selected;
    bool low=false;
    std::uint32_t condition=0;
    std::array<IndexGuard,16> guards;
    unsigned filters=0;
    FixedIndexBits fixed;
    for (unsigned n=0;n<32;++n) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        bool taken;
        const bool bounded=table && count;
        if (!incoming(image,ip,taken,ins,ops,out,!bounded)) break;
        const auto m=ins.mnemonic;
        if (condition && (m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST) && index>=0 &&
            ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && gpr(ops[0].reg.value)==index) {
            const bool test=m==ZYDIS_MNEMONIC_TEST;
            const bool self=test && ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[0].reg.value==ops[1].reg.value;
            if (!self && ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return false;
            const auto rhs=self ? UINT64_MAX : ops[1].imm.value.u;
            const bool inclusive=condition==(cf|zf);
            if (!test && (inclusive || condition==cf) && rhs<=256u-inclusive &&
                (ops[0].size==64 || (low && ops[0].size==32))) {
                const unsigned bound=static_cast<unsigned>(rhs)+inclusive;
                if (!bound || stride<8) return false;
                if (!count) selected=constant(image,ip,ops[0],out);
                count=count ? std::min(count,bound) : bound;
                if (selected && *selected>=count) return false;
            } else {
                if (filters==guards.size() || (low && ops[0].size==64)) return false;
                guards[filters++]={rhs,condition,ops[0].size,stride,test,high_byte(ops[0].reg.value)};
            }
            condition=0;
            continue;
        }
        if (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVZX && m!=ZYDIS_MNEMONIC_LEA &&
            m!=ZYDIS_MNEMONIC_NOP) condition=0;
        if (ins.meta.category==ZYDIS_CATEGORY_COND_BR) {
            // An unrelated field test can guard the call after the address
            // is formed. Only an adjacent unsigned comparison can bound it.
            if (!flag_branch(ins)) return false;
            condition=condition_set(ins.opcode);
            if (!taken) condition=~condition;
            continue;
        }
        if (m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_ENDBR64 || m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST ||
            (m==ZYDIS_MNEMONIC_JMP && ins.raw.imm[0].is_relative)) continue;
        // A compiler can schedule unrelated loads between two tests. Follow
        // copies of the bounded index but stop at its defining operation.
        if (bounded) {
            if (ins.operand_count_visible<2 || ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) break;
            if (gpr(ops[0].reg.value)!=index) {
                if (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX || m==ZYDIS_MNEMONIC_MOVSX ||
                    m==ZYDIS_MNEMONIC_MOVSXD || m==ZYDIS_MNEMONIC_LEA || m==ZYDIS_MNEMONIC_ADD ||
                    m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_AND ||
                    m==ZYDIS_MNEMONIC_OR) continue;
                break;
            }
            if (m==ZYDIS_MNEMONIC_MOV && ops[0].size>=32 &&
                ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && gpr(ops[1].reg.value)>=0) {
                index=gpr(ops[1].reg.value);
                low|=ops[0].size==32;
                continue;
            }
            fixed.producer(ins,ops);
            break;
        }
        if (ins.operand_count_visible<2 || ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
        const auto dst=gpr(ops[0].reg.value);
        if (dst<0) return false;
        const bool copy=ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && gpr(ops[1].reg.value)>=0 && m==ZYDIS_MNEMONIC_MOV;
        if (!table && index<0 && dst==base && ops[0].size==64) {
            if (m==ZYDIS_MNEMONIC_ADD && ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER) {
                index=gpr(ops[1].reg.value);
                if (index<0 || base==index) return false;
                continue;
            }
            if (m==ZYDIS_MNEMONIC_LEA && ins.address_width==64 && gpr(ops[1].mem.index)>=0) {
                base=gpr(ops[1].mem.base);
                index=gpr(ops[1].mem.index);
                if (base<0 || base==index) return false;
                stride=ops[1].mem.scale;
                field+=ops[1].mem.disp.value;
                continue;
            }
        }
        // ADD is commutative. Determine which input is the scaled index
        // before accepting either input as a static table address.
        if (!table && !count && index>=0 && stride==1 && !low &&
            ((dst==base && (m==ZYDIS_MNEMONIC_SHL || m==ZYDIS_MNEMONIC_IMUL)) ||
             (dst==index && m==ZYDIS_MNEMONIC_LEA && ops[1].mem.base==ZYDIS_REGISTER_RIP)))
            std::swap(base,index);
        if (!count && dst==index && ops[0].size==64) {
            unsigned factor=0;
            if (m==ZYDIS_MNEMONIC_SHL && ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && ops[1].imm.value.u<=12)
                factor=1u<<ops[1].imm.value.u;
            if (m==ZYDIS_MNEMONIC_IMUL && ins.operand_count_visible==3 &&
                ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[2].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                ops[2].imm.value.u<=4096) {
                index=gpr(ops[1].reg.value);
                factor=static_cast<unsigned>(ops[2].imm.value.u);
            }
            if (m==ZYDIS_MNEMONIC_LEA && ins.address_width==64 && !ops[1].mem.disp.value &&
                ops[1].mem.base==ops[1].mem.index && gpr(ops[1].mem.base)>=0) {
                index=gpr(ops[1].mem.base);
                factor=1+ops[1].mem.scale;
            }
            if (factor) {
                if (stride>4096/factor || (!table && index==base)) return false;
                stride*=factor;
                continue;
            }
        }
        if (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVZX && m!=ZYDIS_MNEMONIC_LEA) return false;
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
        if (!table && base==index) return false;
    }
    if (!table || !count || stride<8) return false;
    const auto first=std::int64_t(*table)+field;
    const auto begin=static_cast<unsigned>(selected.value_or(0));
    for (unsigned i=begin;i<(selected ? begin+1 : count);++i) {
        if ((i & fixed.mask)!=fixed.bits ||
            std::any_of(guards.begin(),guards.begin()+filters,[&](const auto &g){return !g.accepts(i,stride);}))
            continue;
        const auto address=first+stride*i;
        if (address<0 || address+8>image.pe.image_size) {
            out.complete=false;
            continue;
        }
        const auto target=slots.get(static_cast<std::uint32_t>(address));
        if (!target) out.complete=false;
        else if (std::find(out.values.begin(),out.values.end(),*target)==out.values.end()) out.values.push_back(*target);
    }
    return true;
}

// Calculate the possible output flags of one instruction. Unmodified and
// unknown flags are free in the result. A caller can project out flags that
// a later instruction has already replaced by passing its live mask.
std::uint32_t TransferPaths::written_flags(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &ins,
        const ZydisDecodedOperand *operands,ZyanU32 live,TransferTargets &out) const {
    const auto &effects=*ins.cpu_flags;
    ZyanU32 known=effects.set_0|effects.set_1, bits=effects.set_1;
    const auto m=ins.mnemonic;
    const bool dec=m==ZYDIS_MNEMONIC_DEC, inc=m==ZYDIS_MNEMONIC_INC;
    const bool sub=m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_SUB || dec;
    const bool add=m==ZYDIS_MNEMONIC_ADD || inc;
    const bool bit_and=m==ZYDIS_MNEMONIC_TEST || m==ZYDIS_MNEMONIC_AND;
    const bool bit_xor=m==ZYDIS_MNEMONIC_XOR;
    constexpr ZyanU32 arithmetic=ZYDIS_CPUFLAG_CF|ZYDIS_CPUFLAG_OF|ZYDIS_CPUFLAG_ZF|ZYDIS_CPUFLAG_SF|ZYDIS_CPUFLAG_PF;
    if ((effects.modified&live) && (sub || add || bit_and || bit_xor || m==ZYDIS_MNEMONIC_OR)) {
        ZydisDecodedInstruction decoded;
        ZydisDecodedOperand local[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!operands && intel_decoder().read(image.at(ip,true),decoded,local)) operands=local;
        if (operands && ins.operand_count_visible==(inc || dec ? 1 : 2)) {
            const auto &lhs=operands[0];
            const unsigned width=lhs.size;
            if (width==8 || width==16 || width==32 || width==64) {
                const auto mask=value_mask(width), sign=UINT64_C(1)<<(width-1);
                const bool same=ins.operand_count_visible==2 && lhs.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                                operands[1].type==ZYDIS_OPERAND_TYPE_REGISTER && lhs.reg.value==operands[1].reg.value;
                if (same && (sub || bit_xor)) {
                    known|=arithmetic;
                    bits=result_flags(0,sign);
                } else {
                    auto b=inc || dec ? std::optional<std::uint64_t>(1) : constant(image,ip,operands[1],out);
                    if (b) {
                        *b&=mask;
                        if (!*b && (sub || add)) known|=ZYDIS_CPUFLAG_CF|ZYDIS_CPUFLAG_OF;
                        if (bit_and && !*b) {
                            known|=arithmetic;
                            bits=result_flags(0,sign);
                        } else if (auto a=constant(image,ip,lhs,out)) {
                            *a&=mask;
                            const auto result=(sub ? *a-*b : add ? *a+*b : bit_and ? *a&*b : bit_xor ? *a^*b : *a|*b)&mask;
                            const bool carry=sub ? *a<*b : add && result<*a;
                            const bool overflow=sub ? ((*a^*b)&(*a^result)&sign)!=0 : add && (~(*a^*b)&(*a^result)&sign)!=0;
                            known|=arithmetic;
                            bits=result_flags(result,sign)|(carry ? ZYDIS_CPUFLAG_CF : 0)|(overflow ? ZYDIS_CPUFLAG_OF : 0);
                        }
                    }
                }
            }
        }
    }
    std::uint32_t possible=UINT32_MAX;
    known &= live & (effects.modified|effects.set_0|effects.set_1);
    for (unsigned i=0;i<flag_names.size();++i)
        if (known&flag_names[i]) possible &= bits&flag_names[i] ? flag_sets[i] : ~flag_sets[i];
    return possible;
}

// Project each incoming branch onto the flags still live at the consumer.
// E.g. falling through JBE proves CF=0 even if INC subsequently replaces ZF.
std::uint32_t TransferPaths::flag_states(const Image &image,std::uint32_t ip,std::uint32_t predicate,
        TransferTargets &out) const {
    ZyanU32 live=0;
    for (unsigned i=0;i<flag_names.size();++i)
        if (flip(predicate,i)!=predicate) live|=flag_names[i];
    std::uint32_t possible=UINT32_MAX;
    for (unsigned n=0;n<32;++n) {
        bool taken;
        ZydisDecodedInstruction ins;
        if (!incoming(image,ip,taken,ins,nullptr,out)) return possible;
        if (flag_branch(ins)) {
            const auto branch=condition_set(ins.opcode);
            possible &= forget(taken ? branch : ~branch,~live);
            if (!(possible&predicate) || !(possible&~predicate)) return possible;
        }
        if (ins.meta.category==ZYDIS_CATEGORY_CALL || ins.meta.category==ZYDIS_CATEGORY_SYSCALL ||
            ins.meta.category==ZYDIS_CATEGORY_INTERRUPT) return possible;
        if (ins.cpu_flags) {
            const auto &f=*ins.cpu_flags;
            const auto changed=(f.modified|f.set_0|f.set_1|f.undefined)&live;
            if (!changed) continue;
            possible &= written_flags(image,ip,ins,nullptr,changed,out);
            live &= ~changed;
            if (!live || !(possible&predicate) || !(possible&~predicate)) return possible;
        }
    }
    out.complete=false;
    return possible;
}

TransferTargets TransferFlow::resolve(const Image &image,FilePointers &slots,std::uint32_t site,PointerSource input,
                                     const std::function<unsigned(std::uint32_t)> &previous) {
    if (!available()) {
        TransferTargets result;
        result.complete=false;
        result.depends_on(site);
        return result;
    }
    TransferPaths paths{previous,[&](auto ip){return (roots.word(ip)&(UINT64_C(1)<<(ip%64)))!=0;},
                        [&](auto ip,const auto &visit){return predecessors(ip,visit);}};
    return paths.resolve(image,slots,site,input);
}

TransferTargets TransferPaths::resolve(const Image &image,FilePointers &slots,std::uint32_t site,PointerSource input) const {
    constexpr unsigned budget=192;
    std::array<State,budget> states;
    unsigned size=1;
    states[0]={site,input};
    TransferTargets out;
    if (input.table) {
        out.depends_on(site);
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!intel_decoder().read(image.at(site,true),ins,ops) || !indexed_pointer(ins,ops[0]) ||
            !pointer_table(image,slots,site,ops[0],out) || out.values.empty()) out.complete=false;
        return out;
    }
    auto enqueue=[&](std::uint32_t ip,PointerSource source,std::uint32_t flags) {
        State state{ip,source,flags};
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
        if (root(at)) out.complete=false;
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
            if (fallthrough && (ip+ins.length!=at || cat==ZYDIS_CATEGORY_UNCOND_BR ||
                terminal_instruction(ins,image.pe.subsystem))) return;
            found=true;
            auto flags=required;
            if (flag_branch(ins)) {
                const auto branch=condition_set(ins.opcode);
                flags&=fallthrough ? ~branch : branch;
                if (!flags) return;
            }
            if (flags!=UINT32_MAX && ins.cpu_flags) {
                const auto &f=*ins.cpu_flags;
                const auto changed=f.modified|f.set_0|f.set_1|f.undefined;
                if (changed) {
                    flags &= written_flags(image,ip,ins,ops,changed,out);
                    if (!flags) return;
                    flags=forget(flags,changed);
                }
            }
            if (cat==ZYDIS_CATEGORY_CALL) flags=UINT32_MAX;
            auto push=[&](std::uint32_t where,PointerSource key){enqueue(where,key,flags);};
            auto accept=[&](std::optional<std::uint32_t> value,bool low) {
                if (flags==UINT32_MAX || (flags&flag_states(image,ip,flags,out))) record(value,low);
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
                else if (!low && indexed_pointer(ins,v)) {
                    const auto possible=flags==UINT32_MAX ? flags : flag_states(image,ip,flags,out);
                    if (!(possible&flags)) return;
                    if ((possible&~flags) || !pointer_table(image,slots,ip,v,out)) out.complete=false;
                } else if (auto slot=static_address(image,ip,ins,v); slot && v.size==64) accept(slots.get(*slot),low);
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
                    const auto yes=condition_set(ins.opcode);
                    flags&=flag_states(image,ip,yes,out);
                    if (flags&~yes) enqueue(ip,old,flags&~yes);
                    flags&=yes;
                    if (flags) source(ops[1],low);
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
