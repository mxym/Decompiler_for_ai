#include "native_conditions.hpp"
#include "native_callback_lanes.hpp"
#include "native_xref_flow.hpp"
#include "native_transfer_frontier.hpp"
#include "native_xref_request.hpp"
#include "native_pointer_returns.hpp"
#include "native_dispatch_targets.hpp"
#include "native_function.hpp"
#include "native_local.hpp"
#include "native_abi_summary.hpp"
#include "native_xref_decode.hpp"
#include "native_xref_index.hpp"
#include "native_value_flags.hpp"
#include "native_memory_ssa.hpp"
#include "native_micro_ir.hpp"
#include "metadata/language_metadata.hpp"
#include <bit>
#include <type_traits>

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
bool TransferFlow::prepare_readers() {
    // Complete a pending packed run and the lazy sorts before sharing
    // predecessor data. No branch or root may be added during this pass.
    if (!available()) return false;
    for (auto &page:pages) {
        if (page.sorted) continue;
        Request::check();
        std::sort(page.edges.begin(),page.edges.end());
        page.sorted=true;
    }
    return true;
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
    packing=std::async(std::launch::async | std::launch::deferred,
        [stop=Request::token()](std::vector<Page> items) {
            Request context(stop);
            return pack(std::move(items));
        },std::move(frozen));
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
        Request::check();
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
bool TransferFlow::predecessors(std::uint32_t ip,const std::function<void(std::uint32_t)> &visit,unsigned limit) {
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
            if (++count>limit) return false;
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

// For bounded export windows and rechecked runtime extents, after all
// transfers have settled. Both walks start with unknown inputs and
// cannot cover another root or an edge from outside to an interior byte.
bool TransferFlow::single_entry_switch(const Image &image,InstructionStarts &visited,std::uint32_t first,std::uint32_t end,
                                       std::uint32_t jump,std::span<const std::uint8_t> verified) {
    // For a joint proof the forward solver supplies every reachable
    // instruction length. Match starts in both directions, including
    // roots and labels which could not be decoded by the global walk.
    const bool joint=!verified.empty();
    if (joint && verified.size()!=end-first) return false;
    std::size_t checked=0;
    if (!available() || !(roots.word(first)&(UINT64_C(1)<<(first%64)))) return false;
    const auto code=image.at(first,true);
    if (code.size()<end-first) return false;
    // An instruction starting just before the export can fall through
    // *past* its first byte without contributing an explicit predecessor.
    const auto begin=first>14 ? first-14 : 0;
    std::uint64_t after=begin;
    for (std::uint64_t pos=begin;pos<end;pos=(pos&~UINT64_C(63))+64) {
        const auto base=static_cast<std::uint32_t>(pos);
        const auto hi=static_cast<unsigned>(std::min<std::uint64_t>(63,end-1-(pos&~UINT64_C(63))));
        const auto mask=(UINT64_MAX<<(pos%64)) & (UINT64_MAX>>(63-hi));
        auto starts=visited.word(base)&mask;
        if (!joint && !starts) continue;
        const auto labels=entries.word(base);
        const auto independent=roots.word(base);
        if (joint && ((labels|independent)&mask&~starts)) return false;
        while (starts) {
            const auto bit=std::countr_zero(starts);
            const auto ip=(base&~63u)+bit;
            starts&=starts-1;
            ZydisDecodedInstruction ins;
            const auto bytes=ip<first ? image.at(ip,true) : code.subspan(ip-first);
            if (ip<after || !intel_decoder().read(bytes,ins,nullptr)) return false;
            after=std::uint64_t(ip)+ins.length;
            if (after>end) return false;
            if (ip<first) {
                if (joint && after>first) return false;
                continue;
            }
            if (joint && verified[ip-first]!=ins.length) return false;
            ++checked;
            const auto cat=ins.meta.category;
            const bool replayed=joint && (ins.mnemonic==ZYDIS_MNEMONIC_INT3 || ins.mnemonic==ZYDIS_MNEMONIC_UD2);
            if ((!joint && cat==ZYDIS_CATEGORY_CALL) || (cat==ZYDIS_CATEGORY_INTERRUPT && !replayed) ||
                cat==ZYDIS_CATEGORY_SYSRET || cat==ZYDIS_CATEGORY_SYSCALL || cat==ZYDIS_CATEGORY_SYSTEM ||
                (cat==ZYDIS_CATEGORY_RET && (ins.mnemonic!=ZYDIS_MNEMONIC_RET ||
                    ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR)) ||
                ins.mnemonic==ZYDIS_MNEMONIC_HLT || (!replayed && undefined_opcode(ins.mnemonic))) return false;
            if (cat==ZYDIS_CATEGORY_UNCOND_BR || cat==ZYDIS_CATEGORY_COND_BR) {
                if (!ins.raw.imm[0].is_relative) {
                    if (!joint && ip!=jump) return false;
                } else {
                    const auto target=static_cast<std::int64_t>(after)+ins.raw.imm[0].value.s;
                    if (target<first || target>=end) return false;
                }
            }
            if (ip==first) continue;
            if (independent&(UINT64_C(1)<<bit)) return false;
            if (!(labels&(UINT64_C(1)<<bit))) continue;
            bool internal=true,found=false;
            if (!predecessors(ip,[&](auto source) {
                found=true;
                if (source<first || source>=end) internal=false;
            }) || !found || !internal) return false;
        }
    }
    return !joint || checked==static_cast<std::size_t>(std::ranges::count_if(verified,
        [](auto n) {return n && n!=255;}));
}
namespace {
int gpr(ZydisRegister reg) {
    return gpr_number(reg);
}
// Internal source ids 16..47 name qwords of the sixteen x64 XMM
// registers. A wider alias invalidates both lanes on an unknown write.
int vector_id(ZydisRegister reg) {
    const auto kind=ZydisRegisterGetClass(reg);
    if (kind!=ZYDIS_REGCLASS_XMM && kind!=ZYDIS_REGCLASS_YMM && kind!=ZYDIS_REGCLASS_ZMM) return -1;
    const auto id=static_cast<unsigned>(ZydisRegisterGetId(reg));
    return id<16 ? static_cast<int>(id) : -1;
}
std::optional<PointerSource> packed_store(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v,
                                         std::int64_t delta) {
    if ((delta!=0 && delta!=8) || v[0].size>128 || v[0].size<8*(delta+8) ||
        (v[0].actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) return {};
    const auto lane=callback_lane(ins,static_cast<unsigned>(delta/8));
    if (!lane) return {};
    const auto &src=v[lane->operand];
    if (src.type!=ZYDIS_OPERAND_TYPE_REGISTER || ZydisRegisterGetClass(src.reg.value)!=ZYDIS_REGCLASS_XMM) return {};
    const auto id=vector_id(src.reg.value);
    if (id<0) return {};
    return PointerSource{16+2*id+static_cast<int>(lane->lane)};
}
bool stack_operand(const ZydisDecodedOperand &v,const ZydisDecodedInstruction &ins) {
    return frame_slot(v,ins.address_width) && (v.size==64 || v.size==32);
}

struct FrameShift {
    std::int64_t delta;
    bool pushes=false;
};

std::optional<FrameShift> fixed_frame_shift(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v) {
    const auto m=ins.mnemonic;
    if (m==ZYDIS_MNEMONIC_PUSH && ins.operand_width==64) return FrameShift{-8,true};
    if (m==ZYDIS_MNEMONIC_POP && ins.operand_width==64 && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
        v[0].reg.value!=ZYDIS_REGISTER_RSP) return FrameShift{8};
    if (ins.operand_count_visible!=2 || v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || v[0].size!=64 ||
        v[0].reg.value!=ZYDIS_REGISTER_RSP) return {};
    if ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
        return FrameShift{m==ZYDIS_MNEMONIC_ADD ? v[1].imm.value.s : -v[1].imm.value.s};
    if (m==ZYDIS_MNEMONIC_LEA && ins.address_width==64 && v[1].mem.base==ZYDIS_REGISTER_RSP &&
        v[1].mem.index==ZYDIS_REGISTER_NONE) return FrameShift{v[1].mem.disp.value};
    return {};
}

bool unknown_frame_write(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops,
                         const ZydisDecodedOperand &operand) {
    if (operand.type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr(operand.reg.value)!=4) return false;
    const auto shift=fixed_frame_shift(ins,ops);
    return !shift || shift->delta<-TransferBudget::fixed_frame_delta || shift->delta>TransferBudget::fixed_frame_delta;
}

bool initial_barrier(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops,
                     const ZydisDecodedOperand &operand) {
    if (!(operand.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) return false;
    return unknown_frame_write(ins,ops,operand) || (operand.type==ZYDIS_OPERAND_TYPE_MEMORY &&
        !(frame_slot(operand,ins.address_width) && operand.mem.base==ZYDIS_REGISTER_RSP));
}
// Walk a pointer expression backwards. Each load saves the displacement to
// apply *after* that read. Offsets are sign-extended disp32 / imm32 values.
struct AddressPath {
    std::array<std::int64_t,TransferBudget::pointer_reads> after{};
    std::int64_t delta=0;
    unsigned depth=0;
    bool abi=false,store_barrier=false,spill=false,initial_blocked=false,getter_blocked=false;
    PointerChoice choice;
    bool same_loads(const AddressPath &other) const {
        if (depth!=other.depth || abi!=other.abi || store_barrier!=other.store_barrier ||
            spill!=other.spill || initial_blocked!=other.initial_blocked || getter_blocked!=other.getter_blocked ||
            choice!=other.choice) return false;
        for (unsigned i=0;i<after.size();++i) if (after[i]!=other.after[i]) return false;
        return true;
    }
    bool load(std::int64_t displacement) {
        if (depth==after.size()) return false;
        after[depth++]=delta;
        store_barrier=false;
        delta=displacement;
        return true;
    }
    bool prepend(const ReturnedPointer &v) {
        if (v.depth>after.size()-depth) return false;
        if (choice.test==UINT32_MAX) choice=v.choice;
        delta+=v.offset[v.depth];
        for (auto i=v.depth;i;--i) load(v.offset[i-1]);
        return true;
    }
    bool empty() const { return !depth && !delta; }
    std::string describe(std::string base) const {
        auto add=[&](std::int64_t offset) {
            if (offset) base+=(offset<0 ? "-0x" : "+0x")+hex_rva(offset<0 ? -offset : offset);
        };
        add(delta);
        for (auto i=depth;i;--i) {
            base="["+base+"]";
            add(after[i-1]);
        }
        if (abi) base+=" (ABI)";
        return base;
    }
};
// Register names describe the effective address at the load. Either
// register may already have been overwritten by the time control leaves.
std::string indexed_load_at(std::uint32_t ip,const ZydisDecodedOperand &memory) {
    const auto &mem=memory.mem;
    std::string text="[";
    text+=ZydisRegisterGetString(mem.base);
    text+='+';
    text+=ZydisRegisterGetString(mem.index);
    if (mem.scale!=1) text+="*"+std::to_string(mem.scale);
    const auto disp=mem.disp.value;
    if (disp) text+=(disp<0 ? "-0x" : "+0x")+hex_rva(disp<0 ? -disp : disp);
    return text+"] @+0x"+hex_rva(ip);
}

unsigned win64_register_jump_length(const Image &image,std::uint32_t site) {
    if (image.symbols || image.sysv_abi() || image.go_code(site)) return 0;
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    return intel_decoder().read(image.at(site,true),ins,ops) &&
           ins.mnemonic==ZYDIS_MNEMONIC_JMP && ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER ? ins.length : 0;
}

// MSVC also re-enters an earlier table at a single, constant row.
// The slot is an unsigned RVA and can lie in the trailing .text bytes
// of this unwind range. Never treat nearby words as additional rows.
std::optional<std::uint32_t> fixed_rva_target(const Image &image,std::uint32_t load,
                                             std::uint32_t site,unsigned length,
                                             const ZydisDecodedOperand &memory,std::uint64_t row) {
    const auto table=memory.mem.disp.value;
    if (table<=0 || table>=image.pe.image_size || row>(image.pe.image_size-table)/4) return {};
    const auto start=static_cast<std::uint32_t>(table),offset=static_cast<std::uint32_t>(row*4);
    const auto slot=start+offset;
    if (!image.readonly_section(start,std::size_t(offset)+4,true) || !image.loader_unchanged(slot,4)) return {};
    const auto range=image.function_range(site);
    const auto data=image.at(slot);
    if (!range || data.size()<4 || load<range->first || load>=site || length>range->second-site) return {};
    const auto after=site+length;
    const auto dest=load_word<std::uint32_t>(data.data());
    if (dest<range->first || dest>=range->second || (load<=dest && dest<after)) return {};
    ZydisDecodedInstruction first;
    if (!intel_decoder().read(image.at(dest,true),first,nullptr) || first.length>range->second-dest) return {};
    if (dest<load && first.length>load-dest) return {};
    if (slot+4>range->first && (start<after || start<dest+first.length)) return {};
    return dest;
}

struct State {
    std::uint32_t ip;
    std::uint32_t flags=UINT32_MAX; // Feasible assignments to the five Jcc flags.
    PointerSource source;
    AddressPath path;
    std::uint16_t link;
};

struct ProofEdge {
    std::uint32_t ip,flags,tested;
    const TransferDecode::Data &at;
    bool fallthrough,sole;
};
using namespace conditions;
std::uint64_t value_mask(unsigned width) { return width==64 ? UINT64_MAX : (UINT64_C(1)<<width)-1; }
bool high_byte(ZydisRegister reg) { return reg>=ZYDIS_REGISTER_AH && reg<=ZYDIS_REGISTER_BH; }

// Other guards can exclude individual records inside the upper bound.
struct IndexGuard {
    std::uint64_t operand;
    std::uint32_t conditions;
    unsigned width, stride;
    bool test, high;
    std::uint32_t state_bit(std::uint64_t index,unsigned final_stride) const {
        const auto mask=value_mask(width);
        const auto lhs=((std::uint64_t(index)*(final_stride/stride))>>(high ? 8 : 0)) & mask;
        return known_flags(width,lhs,operand&mask,test);
    }
    bool accepts(std::uint64_t index,unsigned final_stride) const {
        return (conditions&state_bit(index,final_stride))!=0;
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

// Never publish a prefix of a guarded table if a later slot fails.
// A row shared by different tables may have several destinations.
bool checked_rows(std::span<const std::pair<std::uint64_t,std::uint64_t>> ranges,
                  const auto &read,const auto &publish) {
    std::array<std::pair<unsigned,std::uint32_t>,256> checked;
    unsigned count=0;
    for (auto [base,rows]:ranges) {
        if (count+std::popcount(rows)>checked.size()) return false;
        for (;rows;rows&=rows-1) {
            const auto i=std::countr_zero(rows);
            const auto target=read(base,i);
            if (!target) return false;
            checked[count++]={i,*target};
        }
    }
    for (unsigned k=0;k<count;++k) publish(checked[k].first,checked[k].second);
    return count!=0;
}

// Fold only the straight-line suffix of an actual address index.
// A predecessor join requires the ordinary path-sensitive resolver.
// Every source read shares the same instruction budget, including
// address arithmetic, partial writes and the saved value of a POP.
struct IndexLiteral {
    using Value=fixed_width::Facts;
    const TransferPaths &path;
    const Image &image;
    TransferTargets &uses;
    unsigned fuel=24;
    bool address=false,join=false;

    const TransferDecode::Data *previous(std::uint32_t &ip,TransferDecode::Data &local) {
        uses.depends_on(ip);
        if (!fuel || path.root(ip)) return nullptr;
        const auto len=path.previous(ip);
        if (len>ip || len>15) return nullptr;
        bool incoming=false;
        if (!path.predecessors(ip,[&](auto){incoming=true;})) return nullptr;
        if (incoming) { join=true; return nullptr; }
        if (!len) return nullptr;
        --fuel;
        ip-=len;
        uses.depends_on(ip);
        const auto bytes=image.at(ip,true);
        const auto *d=path.decoded ? path.decoded->read(ip,bytes,local) : TransferDecode::once(bytes,local);
        // An ordinary Jcc leaves the GPRs unchanged on fall-through.
        // A separately arriving branch was excluded above.
        if (!d || d->ins.length!=len) return nullptr;
        return !fixed_width::literal_barrier(d->ins,image.pe.subsystem) || flag_branch(d->ins) ? d : nullptr;
    }

    Value popped(std::uint32_t ip) {
        TransferDecode::Data local;
        while (const auto *d=previous(ip,local)) {
            const auto &ins=d->ins;
            if (ins.mnemonic==ZYDIS_MNEMONIC_PUSH && ins.operand_width==64) {
                const auto &op=d->ops[0];
                if (op.type==ZYDIS_OPERAND_TYPE_REGISTER) return before(ip,op.reg.value);
                if (op.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                    if (ins.raw.imm[0].size==8) return Value::exact(static_cast<std::int8_t>(op.imm.value.u));
                    if (ins.raw.imm[0].size==32) return Value::exact(static_cast<std::int32_t>(op.imm.value.u));
                }
                return {};
            }
            for (unsigned k=0;k<ins.operand_count;++k) {
                const auto &v=d->ops[k];
                if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                if (v.type==ZYDIS_OPERAND_TYPE_MEMORY ||
                    (v.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr(v.reg.value)==4)) return {};
            }
        }
        return {};
    }

    Value definition(std::uint32_t ip,const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
        const auto &dst=ops[0];
        if (!ins.operand_count_visible || (dst.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) return {};
        if (ins.mnemonic==ZYDIS_MNEMONIC_POP && dst.size==64 && ins.operand_width==64) return popped(ip);
        if (address && ins.mnemonic==ZYDIS_MNEMONIC_LEA && dst.size==64)
            if (const auto rva=static_address(image,ip,ins,ops[1]))
                return Value::exact(image.pe.image_base+*rva);
        if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && (dst.size==8 || dst.size==16)) {
            const auto &src=ops[1];
            const auto old=before(ip,dst.reg.value);
            Value part;
            if (src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) part=Value::exact(src.imm.value.u);
            else if (src.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const auto x=gpr(src.reg.value)==gpr(dst.reg.value) ? old : before(ip,src.reg.value);
                part=x.slice(src.size,fixed_width::byte_shift(src.reg.value));
            }
            const auto shift=fixed_width::byte_shift(dst.reg.value);
            const auto mask=value_mask(dst.size)<<shift;
            return Value::bits((old.known&~mask)|((part.known<<shift)&mask),
                               (old.value&~mask)|((part.value<<shift)&mask));
        }
        return fixed_width::gpr_definition(ins,ops,[&](ZydisRegister r,unsigned * = nullptr) {
            return before(ip,r);
        });
    }

    Value before(std::uint32_t ip,ZydisRegister reg) {
        const auto id=gpr(reg);
        if (id<0 || id==4) return {};
        TransferDecode::Data local;
        while (const auto *d=previous(ip,local)) {
            const auto &ins=d->ins;
            for (unsigned k=0;k<ins.operand_count;++k) {
                const auto &dst=d->ops[k];
                if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr(dst.reg.value)!=id ||
                    !(dst.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                return k ? Value{} : definition(ip,ins,d->ops);
            }
        }
        return {};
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
    if (!predecessors(ip,[&](auto addr){if (!count++) {source=addr; taken=true;}})) {
        out.complete=false;
        if (!one_path) return false;
    }
    if (count>1) {
        if (!one_path) return false;
        out.complete=false;
    }
    if (!count || (taken && !intel_decoder().read(image.at(source,true),ins,ops))) return false;
    ip=source;
    out.depends_on(ip);
    return true;
}

bool TransferPaths::literal_index(const Image &image,std::span<const std::uint32_t> sequence,ZydisRegister index) {
    if (sequence.size()<2) return false;
    TransferPaths path;
    path.previous=[sequence](std::uint32_t ip) {
        auto it=std::lower_bound(sequence.begin(),sequence.end(),ip);
        if (it==sequence.begin() || it==sequence.end() || *it!=ip || ip-it[-1]>15) return 0u;
        return ip-it[-1];
    };
    path.root=[first=sequence.front()](auto ip){return ip==first;};
    path.predecessors=[](auto,const Visit &){return true;};
    TransferTargets result;
    ZydisDecodedOperand op{};
    op.type=ZYDIS_OPERAND_TYPE_REGISTER;
    op.size=64;
    op.reg.value=index;
    return IndexLiteral{path,image,result}.before(sequence.back(),index).full() ||
           path.constant(image,sequence.back(),op,result).has_value();
}

// Recover literal scalar operands on a unique incoming path. Partial writes,
// implicit clobbers and independent entries stop the proof.
std::optional<std::uint64_t> TransferPaths::constant(const Image &image,std::uint32_t ip,
        const ZydisDecodedOperand &operand,TransferTargets &out,std::uint64_t *possible_bits) const {
    if (possible_bits) *possible_bits=UINT64_MAX;
    std::uint64_t keep=UINT64_MAX;
    if (operand.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) return operand.imm.value.u;
    if (operand.type!=ZYDIS_OPERAND_TYPE_REGISTER || high_byte(operand.reg.value) || gpr(operand.reg.value)<0) return {};
    int reg=gpr(operand.reg.value);
    unsigned width=operand.size;
    // Walk through fixed additions in reverse, then replay each at its
    // original width. A 32-bit result must zero-extend before a later
    // 64-bit operation. Do not move a mask across a carry.
    struct Step { std::uint64_t delta,mask; };
    std::array<Step,4> changes;
    unsigned changed=0;
    auto finish=[&](std::uint64_t value) {
        value&=value_mask(width)&keep;
        while (changed) {
            const auto &op=changes[--changed];
            value=(value+op.delta)&op.mask;
        }
        return value;
    };
    for (unsigned n=0;n<16;++n) {
        bool taken;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!incoming(image,ip,taken,ins,v,out)) return {};
        const auto m=ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST ||
            flag_branch(ins) || (m==ZYDIS_MNEMONIC_JMP && ins.raw.imm[0].is_relative)) continue;
        if (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVZX && m!=ZYDIS_MNEMONIC_LEA &&
            m!=ZYDIS_MNEMONIC_XOR && m!=ZYDIS_MNEMONIC_SUB && m!=ZYDIS_MNEMONIC_AND &&
            m!=ZYDIS_MNEMONIC_ADD && m!=ZYDIS_MNEMONIC_OR &&
            m!=ZYDIS_MNEMONIC_INC && m!=ZYDIS_MNEMONIC_DEC) return {};
        if (v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr(v[0].reg.value)!=reg) continue;
        if (high_byte(v[0].reg.value) || (v[0].size<width && v[0].size!=32)) return {};
        width=std::min<unsigned>(width,v[0].size);
        if ((m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            v[0].reg.value==v[1].reg.value) return finish(0);
        const bool unary=m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC;
        if (unary || ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) &&
                     v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)) {
            if (possible_bits || changed==changes.size()) return {};
            const auto amount=unary ? UINT64_C(1) : v[1].imm.value.u;
            const auto delta=(m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_ADD) ? amount : 0-amount;
            changes[changed++]={delta,value_mask(width)&keep};
            keep=UINT64_MAX;
            continue;
        }
        if (m==ZYDIS_MNEMONIC_AND && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            keep&=v[1].imm.value.u&value_mask(width);
            if (!keep) return finish(0);
            if (possible_bits) *possible_bits=keep;
            continue;
        }
        if (m==ZYDIS_MNEMONIC_LEA && ins.address_width==64) {
            if (auto rva=static_address(image,ip,ins,v[1])) return finish(image.pe.image_base+*rva);
        }
        if (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVZX) return {};
        if (v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) return finish(v[1].imm.value.u);
        if (v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || high_byte(v[1].reg.value) || gpr(v[1].reg.value)<0) return {};
        reg=gpr(v[1].reg.value);
        width=std::min<unsigned>(width,v[1].size);
    }
    return {};
}

std::optional<std::uint64_t> TransferPaths::exact_register(const Image &image,std::uint32_t site,unsigned reg) const {
    ZydisDecodedOperand operand{};
    operand.type=ZYDIS_OPERAND_TYPE_REGISTER;
    operand.size=64;
    operand.reg.value=ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,static_cast<ZyanU8>(reg));
    TransferTargets proof;
    const auto value=constant(image,site,operand,proof);
    return proof.complete ? value : std::nullopt;
}

// The three consumers differ in what constitutes an answer. They must
// agree on control-flow edges, byte boundaries, and the condition mask
// reaching each operand. A table retains the tested mask before the
// comparison's flags are forgotten.
template<class Point,class Step,class Miss,class Fast>
void TransferPaths::proof_inputs(const Image &image,const Point &point,TransferTargets &out,
                                 unsigned *guards,Step step,Miss miss,Fast fast,bool *unique) const {
    bool found=false;
    const auto visit=[&](std::uint32_t ip,bool fallthrough,bool sole) {
        const auto bytes=image.at(ip,true);
        constexpr bool shortcut=!std::is_same_v<Fast,std::nullptr_t>;
        if constexpr (shortcut) {
            if (fallthrough && fast(ip,bytes)) {found=true;return;}
        } else out.depends_on(ip);
        TransferDecode::Data local;
        const auto *data=shortcut && decoded ? decoded->read(ip,bytes,local) : TransferDecode::once(bytes,local);
        if (!data) {miss();return;}
        const auto &ins=data->ins;
        const auto cat=ins.meta.category;
        if (fallthrough && (ip+ins.length!=point.ip || cat==ZYDIS_CATEGORY_UNCOND_BR ||
                            terminal_instruction(ins,image.pe.subsystem))) return;
        if (found && unique) *unique=false;
        found=true;
        auto flags=point.flags;
        std::uint32_t tested=UINT32_MAX;
        if (flag_branch(ins)) {
            const auto cc=condition_set(ins.opcode);
            flags&=fallthrough ? ~cc : cc;
            if (!flags) return;
        }
        if (flags!=UINT32_MAX && ins.cpu_flags) {
            const auto &f=*ins.cpu_flags;
            const auto changed=f.modified|f.set_0|f.set_1|f.undefined;
            if (changed) {
                // Only the full written mask is invariant. Replay the
                // dependency range even when the decoded row is shared.
                if (data==&local) flags&=written_flags(image,ip,ins,data->ops,changed,out);
                else {
                    auto &fact=data->written;
                    if (!fact.ready) {
                        TransferTargets dependencies;
                        const auto possible=written_flags(image,ip,ins,data->ops,changed,dependencies);
                        fact={possible,dependencies.first_page,dependencies.last_page,dependencies.complete,true};
                    }
                    flags&=fact.possible;
                    out.first_page=std::min(out.first_page,fact.first_page);
                    out.last_page=std::max(out.last_page,fact.last_page);
                    out.complete&=fact.complete;
                }
                if (!flags) return;
                tested=flags;
                flags=forget(flags,changed);
            }
        }
        if (cat==ZYDIS_CATEGORY_CALL) flags=UINT32_MAX;
        step(ProofEdge{ip,flags,tested,*data,fallthrough,sole});
    };
    // Table projections already constrain each arm at the comparison.
    // Their raw predecessor set need not fit the look-ahead guard buffer.
    bool complete;
    if (guards) complete=paths_to(image,point.ip,out,*guards,visit);
    else {
        if (const auto len=previous(point.ip)) visit(point.ip-len,true,false);
        complete=predecessors(point.ip,[&](auto ip){visit(ip,false,false);});
    }
    if (!complete || !found) miss();
}

// Track the table pointer and its selector on the same incoming path.
// Combining their independent value sets would invent edges at a join.
TransferPaths::TableInputs TransferPaths::table_inputs(const Image &image,std::uint32_t at,
        ZydisRegister address,ZydisRegister index,TransferTargets &out,bool local,std::uint32_t arm,
        std::uint32_t arm_base,unsigned limit) const {
    struct Change {
        std::uint64_t add;
        unsigned scale,width;
        bool operator==(const Change &) const = default;
    };
    struct Term {
        int reg; // register, -1 literal, -2 unknown, -3 infeasible, -4 spill
        unsigned width=64;
        std::uint64_t value=0;
        std::array<Change,4> changes{};
        unsigned count=0;
        // A comparison on one incoming arm bounds only that arm. Keep
        // the operand width until a full definition proves the high bits.
        std::uint64_t domain=UINT64_MAX;
        unsigned guarded=0;
        std::int64_t stack=0;
        bool operator==(const Term &) const = default;
        void constrain(unsigned bits,std::uint64_t allowed) {
            // Each bound covers a prefix of the low bits. The widest
            // bound establishes that the value fits. Narrower tests still
            // filter individual rows within that range.
            guarded=std::max(guarded,bits);
            domain&=allowed;
        }
        void transform(unsigned scale,std::uint64_t add) {
            domain=UINT64_MAX;
            guarded=0;
            if (count==changes.size()) {*this=Term{-2};return;}
            changes[count++]={add,scale,width};
            width=64;
        }
        void literal(std::uint64_t n) {
            n&=value_mask(width);
            if (n<64 ? !(domain&(UINT64_C(1)<<n)) : guarded>=width) {
                *this=Term{-3}; // the literal contradicts a guard on this edge
                return;
            }
            for (auto i=count;i;--i) {
                const auto &c=changes[i-1];
                // A zero scale replaces just the low byte written by SETcc.
                n=(c.scale ? n*c.scale+c.add : (n&~UINT64_C(255))|c.add)&value_mask(c.width);
            }
            *this=Term{-1,64,n};
        }
    };
    struct Point {
        std::uint32_t ip,flags;
        Term base,selector;
        std::uint16_t group=0,link=0;
        bool abi=false;
    };
    TableInputs result;
    bool by_convention=false;
    // Once a selector becomes a literal, earlier instructions can only
    // affect its table base and flags. Share that suffix for all small
    // literals with the exact same base expression and flag constraints.
    // Edges run in reverse execution order, including through loops.
    struct Group { std::uint64_t rows=0; unsigned first=0; bool queued=false; };
    struct Link { unsigned dest,next; };
    struct Exit { unsigned group; std::uint64_t base; bool abi; };
    std::vector<Group> groups;
    std::vector<Link> links;
    std::vector<Exit> exits;
    auto append=[&](std::uint64_t va,std::uint64_t selector,bool abi) {
        if (abi) {
            if (selector<64) result.abi_indices|=UINT64_C(1)<<selector;
            else result.closed=false;
            return;
        }
        const auto pair=std::pair{va,selector};
        if (std::find(result.pairs.begin(),result.pairs.end(),pair)!=result.pairs.end()) return;
        if (result.pairs.size()==64) {result.closed=false;return;}
        result.pairs.push_back(pair);
    };
    auto finish=[&](const Point &p) {
        if (p.selector.guarded>=p.selector.width && !p.selector.domain) return;
        if (p.base.reg!=-1) {result.base_known=result.closed=false;return;}
        if (!result.base) result.base=p.base.value;
        else if (*result.base!=p.base.value) result.distinct=true;
        if (p.group) {
            if (exits.size()<8192) exits.push_back({p.group,p.base.value,p.abi});
            else result.closed=false;
        } else if (p.selector.reg==-1) append(p.base.value,p.selector.value,p.abi);
        else if (!p.abi && p.selector.guarded>=p.selector.width && p.selector.domain) {
            // Only a complete union of bounded paths to the same table
            // can establish a dispatch. Keep individual bounds separate
            // from literal evidence until every row has been validated.
            std::uint64_t rows=0;
            for (auto set=p.selector.domain;set;set&=set-1) {
                auto value=p.selector;
                value.literal(std::countr_zero(set));
                if (value.reg!=-1 || value.value>=64) {result.closed=false;return;}
                rows|=UINT64_C(1)<<value.value;
            }
            result.guarded_indices|=rows;
            for (auto &[address,mask]:result.ranges) {
                if (address!=p.base.value) continue;
                mask|=rows;
                return;
            }
            if (result.ranges.size()<8) result.ranges.emplace_back(p.base.value,rows);
            else result.closed=false;
        } else result.closed=false;
    };
    ProofQueue<Point,8192,16,2048> queue(limit);
    auto connect=[&](unsigned parent,unsigned dest,std::uint64_t rows) {
        if (!parent) { groups[dest-1].rows|=rows; return; }
        if (parent==dest) return;
        if (links.size()>=limit*4) {result.closed=false;return;}
        auto &first=groups[parent-1].first;
        links.push_back({dest,first});
        first=static_cast<unsigned>(links.size());
    };
    auto enqueue=[&](Point p) {
        if (p.selector.reg==-3 || p.base.reg==-3) return;
        if (p.base.reg==-2 || (p.base.reg==-1 && (p.selector.reg==-1 || p.selector.reg==-2))) {
            if (p.flags==UINT32_MAX || (flag_states(image,p.ip,p.flags,out)&p.flags)) finish(p);
            return;
        }
        const bool group=p.selector.reg==-1 && p.selector.value<64;
        const auto seed=group ? UINT64_C(1)<<p.selector.value : 0;
        if (group) p.selector.value=0;
        const auto same=[&](const Point &other,std::uint32_t flags) {
            if (p.abi!=other.abi || p.base!=other.base || p.selector!=other.selector) return false;
            if (group) {
                if (other.flags!=flags) return false;
                connect(p.group,other.group,seed);
            }
            return true;
        };
        const auto make=[&](std::uint32_t flags,std::uint16_t head) {
            if (group) {
                groups.emplace_back();
                const auto id=static_cast<std::uint16_t>(groups.size());
                connect(p.group,id,seed);
                p.group=id;
            }
            p.flags=flags;
            p.link=head;
            return p;
        };
        if (!queue.offer(p.ip,p.flags,p.ip^(p.ip>>11),same,make)) finish(p);
    };
    Term input{gpr(index)};
    if (const auto value=IndexLiteral{*this,image,out}.before(at,index);value.full())
        input.literal(value.value);
    enqueue({at,UINT32_MAX,Term{gpr(address)},input});
    while (const auto *current=queue.next()) {
        const auto &point=*current;
        out.depends_on(point.ip);
        if (root(point.ip)) {
            // A separate, local case query may start at a conditional
            // arm with the original table register still live.
            if (point.ip==arm && point.base.reg==gpr(address)) {
                auto seeded=point;
                seeded.base.literal(image.pe.image_base+arm_base);
                if (seeded.base.reg!=-3) finish(seeded);
            } else finish(point);
            continue;
        }
        const auto step=[&](const ProofEdge &edge) {
            const auto ip=edge.ip;
            const auto &ins=edge.at.ins;
            const auto &args=edge.at.ops;
            const auto cat=ins.meta.category;
            const auto m=ins.mnemonic;
            Point next=point;
            next.ip=ip;
            next.flags=edge.flags;
            if (cat==ZYDIS_CATEGORY_CALL) {
                for (auto *term:{&next.base,&next.selector}) {
                    if (term->reg==-4 && !direct_call_preserves(image,ip,ins,ZYDIS_REGISTER_NONE))
                        term->reg=-2;
                    if (term->reg<0) continue;
                    const auto r=ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,static_cast<ZyanU8>(term->reg));
                    if (term->width>term->guarded && !nonvolatile_gpr(r,image.sysv_abi()))
                        term->guarded=0;
                    if (!direct_call_preserves(image,ip,ins,r)) {
                        // A calling convention can justify an interactive
                        // case query, never a confirmed edge in the index.
                        if (local && nonvolatile_gpr(r,image.sysv_abi()) && direct_call_preserves(image,ip,ins,r,true)) {
                            by_convention=true;
                            if (term==&next.base) result.base_known=false;
                            next.abi=true;
                        } else term->reg=-2;
                    }
                }
                enqueue(next);
                return;
            }
            if (cat==ZYDIS_CATEGORY_SYSTEM || cat==ZYDIS_CATEGORY_SYSCALL || cat==ZYDIS_CATEGORY_INTERRUPT) {
                finish(point);
                return;
            }
            if (edge.tested!=UINT32_MAX && (m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST)) {
                auto &key=next.selector;
                const auto &a=args[0],&b=args[1];
                if (key.reg>=0 && a.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr(a.reg.value)==key.reg &&
                    !high_byte(a.reg.value) && a.size && a.size<=64) {
                    const bool test=m==ZYDIS_MNEMONIC_TEST;
                    const auto rhs=test && b.type==ZYDIS_OPERAND_TYPE_REGISTER && b.reg.value==a.reg.value
                                    ? std::optional{value_mask(a.size)} : constant(image,ip,b,out);
                    if (rhs) {
                        const auto operand=*rhs&value_mask(a.size);
                        const bool bounded=test ? operand==value_mask(a.size) && !(edge.tested&~zf)
                                                : operand<64 && !(edge.tested&~(cf|zf));
                        // A wide equality proves the truncated value, but
                        // EAX != 6 cannot exclude AL == 6. For a narrow
                        // comparison filter only the matching low bits.
                        if (bounded || a.size<=key.width) {
                            const IndexGuard guard{operand,edge.tested,a.size,1,test,false};
                            const auto last=bounded ? (test ? 0u : unsigned(operand)) : 63u;
                            std::uint64_t allowed=0;
                            for (unsigned i=0;i<=last;++i)
                                if (guard.accepts(i,1)) allowed|=UINT64_C(1)<<i;
                            key.constrain(bounded ? a.size : 0,allowed);
                            if (!key.domain && key.guarded>=key.width) return;
                        }
                    }
                }
            }
            const bool choice=(cat==ZYDIS_CATEGORY_SETCC || cat==ZYDIS_CATEGORY_CMOV) &&
                              ins.opcode_map==ZYDIS_OPCODE_MAP_0F && ins.operand_count_visible &&
                              args[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                              ((next.base.reg>=0 && next.base.reg==gpr(args[0].reg.value)) ||
                               (next.selector.reg>=0 && next.selector.reg==gpr(args[0].reg.value)));
            // A selector or table base can be spilled independently. Track
            // the bytes relative to RSP at this instruction, including pushes
            // and stack adjustments. Never cross a possible aliasing write.
            auto stack=[&](Term &term) {
                auto lose=[&]{term.reg=-2;};
                auto adjust=[&](std::int64_t delta) {
                    term.stack+=delta;
                    if (term.stack<0 || term.stack>INT32_MAX) lose();
                };
                auto copy=[&](const ZydisDecodedOperand &src) {
                    if (src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) term.literal(src.imm.value.u);
                    else if (src.type==ZYDIS_OPERAND_TYPE_REGISTER && !high_byte(src.reg.value) &&
                             gpr(src.reg.value)>=0 && src.reg.value!=ZYDIS_REGISTER_RSP) {
                        term.reg=gpr(src.reg.value);
                        term.stack=0;
                    } else lose();
                };
                if (const auto shift=fixed_frame_shift(ins,args)) {
                    if (shift->pushes && !term.stack) copy(args[0]);
                    else adjust(shift->delta);
                    return;
                }
                for (unsigned i=0;i<ins.operand_count;++i) {
                    const auto &v=args[i];
                    if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                    if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr(v.reg.value)==4) return lose();
                    if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY) continue;
                    if (static_address(image,ip,ins,v)) continue;
                    if (!frame_slot(v,ins.address_width) || v.mem.base!=ZYDIS_REGISTER_RSP ||
                        !v.size || (v.size&7) || bit_string_index(ins,args)) return lose();
                    const auto offset=v.mem.disp.value;
                    if (offset+v.size/8<=term.stack || term.stack+term.width/8<=offset) continue;
                    if (i || offset!=term.stack || v.size<term.width || m!=ZYDIS_MNEMONIC_MOV) return lose();
                    copy(args[1]);
                    return;
                }
            };
            auto update=[&](Term &term,bool take) {
                if (term.reg==-4) return stack(term);
                if (term.reg<0) return;
                if ((m==ZYDIS_MNEMONIC_CDQE && term.reg==0) ||
                    (m==ZYDIS_MNEMONIC_MOVSXD && args[0].size==64 && gpr(args[0].reg.value)==term.reg &&
                     args[1].type==ZYDIS_OPERAND_TYPE_REGISTER && args[1].size==32)) {
                    // Recover a literal before sign extension. A negative
                    // selector must not be mistaken for a small table row.
                    ZydisDecodedOperand src{};
                    src.type=ZYDIS_OPERAND_TYPE_REGISTER;
                    src.size=32;
                    src.reg.value=m==ZYDIS_MNEMONIC_CDQE ? ZYDIS_REGISTER_EAX : args[1].reg.value;
                    if (const auto value=constant(image,ip,src,out))
                        term.literal(static_cast<std::uint64_t>(static_cast<std::int32_t>(*value)));
                    else term.reg=-2;
                    return;
                }
                for (unsigned i=0;i<ins.operand_count;++i) {
                    const auto &v=args[i];
                    if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) ||
                        gpr(v.reg.value)!=term.reg) continue;
                    if (i) {term.reg=-2;return;}
                    if (choice && cat==ZYDIS_CATEGORY_SETCC && v.size==8 && !high_byte(v.reg.value)) {
                        if (term.width<=8) term.literal(take);
                        else term.transform(0,take);
                        return;
                    }
                    if ((m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC) && v.size>=32) {
                        term.width=std::min<unsigned>(term.width,v.size);
                        term.transform(1,m==ZYDIS_MNEMONIC_INC ? UINT64_C(1) : UINT64_MAX);
                        return;
                    }
                    // At a join the entire selector may not be constant,
                    // but each arm may materialize its own literal.
                    auto fold=[&] {
                        const auto x=IndexLiteral{*this,image,out}.definition(ip,ins,args).slice(term.width);
                        if (x.full()) term.literal(x.value);
                        else term.reg=-2;
                    };
                    if (!choice && !(v.actions&ZYDIS_OPERAND_ACTION_WRITE)) {term.reg=-2;return;}
                    if (v.size<32 || ins.operand_count_visible!=2) return fold();
                    const auto &src=args[1];
                    term.width=std::min<unsigned>(term.width,v.size);
                    if (choice && !take) return;
                    if ((m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX || choice) &&
                        src.type==ZYDIS_OPERAND_TYPE_REGISTER && !high_byte(src.reg.value) && gpr(src.reg.value)>=0) {
                        term.reg=gpr(src.reg.value);
                        term.width=std::min<unsigned>(term.width,src.size);
                    } else if ((m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX || choice) &&
                               frame_slot(src,ins.address_width) && src.mem.base==ZYDIS_REGISTER_RSP &&
                               src.mem.disp.value>=0 && src.size && src.size<=64) {
                        term.width=std::min<unsigned>(term.width,src.size);
                        term.reg=-4;
                        term.stack=src.mem.disp.value;
                    } else if (m==ZYDIS_MNEMONIC_LEA && ins.address_width==64) {
                        if (const auto rva=static_address(image,ip,ins,src)) term.literal(image.pe.image_base+*rva);
                        else {
                            const auto &mem=src.mem;
                            const bool base=mem.base!=ZYDIS_REGISTER_NONE,idx=mem.index!=ZYDIS_REGISTER_NONE;
                            const auto reg=gpr(base ? mem.base : mem.index);
                            if ((base && idx && mem.base!=mem.index) || reg<0) {term=Term{-2};return;}
                            term.reg=reg;
                            term.transform((base ? 1u : 0u)+(idx ? mem.scale : 0u),mem.disp.value);
                        }
                    } else if ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) &&
                               src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                        term.transform(1,m==ZYDIS_MNEMONIC_ADD ? src.imm.value.u : 0-src.imm.value.u);
                    } else if (m==ZYDIS_MNEMONIC_SHL && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                               (src.imm.value.u&(v.size-1))<32) {
                        term.transform(1u<<(src.imm.value.u&(v.size-1)),0);
                    } else if (m==ZYDIS_MNEMONIC_AND && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                               src.imm.value.u<64) {
                        const auto bits=src.imm.value.u;
                        if (auto known=constant(image,ip,v,out)) {
                            term.literal(*known&bits);
                            return;
                        }
                        std::uint64_t allowed=1;
                        for (auto n=bits;n;n=(n-1)&bits) allowed|=UINT64_C(1)<<n;
                        term.constrain(v.size,allowed);
                        term.reg=-2;
                    } else if (m==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
                        term.literal(src.imm.value.u);
                    else if ((m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) &&
                             src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.reg.value==v.reg.value) term.literal(0);
                    else fold();
                    return;
                }
            };
            auto propagate=[&](Point state,bool take) {
                if (!state.flags) return;
                update(state.base,take);
                update(state.selector,take);
                enqueue(state);
            };
            if (choice) {
                const auto yes=condition_set(ins.opcode);
                const auto feasible=next.flags&flag_states(image,ip,yes,out);
                next.flags=feasible&yes;
                propagate(next,true);
                next.flags=feasible&~yes;
                propagate(next,false);
            } else propagate(next,true);
        };
        proof_inputs(image,point,out,nullptr,step,[&]{finish(point);});
    }
    if (!exits.empty()) {
        // A group can receive new states through a back edge after the
        // first visit. Each bit propagates at most once over each link.
        std::vector<unsigned> work;
        for (unsigned i=0;i<groups.size();++i) if (groups[i].rows) {
            groups[i].queued=true;
            work.push_back(i);
        }
        for (unsigned i=0;i<work.size();++i) {
            auto &g=groups[work[i]];
            g.queued=false;
            for (auto n=g.first;n;) {
                const auto &link=links[n-1];
                n=link.next;
                auto &to=groups[link.dest-1];
                if (!(g.rows&~to.rows)) continue;
                to.rows|=g.rows;
                if (!to.queued) {
                    work.push_back(link.dest-1);
                    to.queued=true;
                }
            }
        }
        for (const auto &exit:exits) {
            for (auto states=groups[exit.group-1].rows;states;states&=states-1)
                append(exit.base,std::countr_zero(states),exit.abi);
        }
    }
    result.closed &= !result.pairs.empty() || result.guarded_indices;
    if (by_convention) {
        result.abi_covered=result.closed && result.base_known && !result.distinct &&
                           result.abi_indices && !result.guarded_indices;
        result.closed=false;
    }
    return result;
}

std::uint64_t TransferPaths::successor_rows(const Image &image,std::uint32_t entry,std::uint32_t load,
        std::uint32_t base,ZydisRegister table,ZydisRegister selector) const {
    TransferTargets scratch;
    const auto inputs=table_inputs(image,load,table,selector,scratch,false,entry,base);
    std::uint64_t rows=0;
    for (const auto &[address,index]:inputs.pairs)
        if (address==image.pe.image_base+base && index<64) rows|=UINT64_C(1)<<index;
    return rows;
}

// Reconstruct base + index*stride + field. A 32-bit CMP bounds a 64-bit
// address index only when the code actually zero-extends the selected value.
bool TransferPaths::pointer_table(const Image &image,FilePointers &slots,std::uint32_t ip,
                                const ZydisDecodedOperand &memory,TransferTargets &out,
                                  decltype(TransferTargets::selected) *ranges) const {
    int base=gpr(memory.mem.base),index=gpr(memory.mem.index);
    unsigned stride=index<0 ? 1 : memory.mem.scale;
    auto field=memory.mem.disp.value;
    std::optional<std::uint32_t> table;
    if (base<0) {
        table=image.from_va(static_cast<std::uint64_t>(field));
        if (!table || index<0) return false;
        field=0;
    }
    // Graph edges and physical slots have different identities. A
    // guarded range, a sparse mask and a literal can all have aliases.
    // Index-only scans do not need the per-subscript representation.
    auto publish=[&](std::uint64_t n,std::uint32_t target) {
        if (std::find(out.values.begin(),out.values.end(),target)==out.values.end()) out.values.push_back(target);
        if (ranges && n<=UINT32_MAX) out.selected.emplace_back(static_cast<std::uint32_t>(n),target);
    };
    // An exact subscript needs only its own immutable slot. At a
    // join keep the base and index paired along each incoming path.
    // Never mix a base from one side with the row from the other.
    if (index>=0 && stride==8) {
        IndexLiteral expr{*this,image,out};
        const auto row=expr.before(ip,memory.mem.index);
        auto read=[&](std::uint64_t origin,std::uint64_t n) {
            const auto slot=image.from_va(origin+stride*n+memory.mem.disp.value);
            return slot ? slots.get(*slot) : std::nullopt;
        };
        auto select=[&](std::uint64_t origin,std::uint64_t n) {
            if (const auto target=read(origin,n)) publish(n,*target);
            else out.complete=false;
        };
        if (row.full()) {
            expr.address=true;
            const auto origin=table ? fixed_width::Facts::exact(0) : expr.before(ip,memory.mem.base);
            if (origin.full()) {
                select(origin.value,row.value);
                return true;
            }
        }
        if (expr.join) {
            const auto inputs=table_inputs(image,ip,memory.mem.base,memory.mem.index,out,false,UINT32_MAX,0,128);
            if (inputs.closed && inputs.base_known) {
                if (inputs.guarded_indices && !checked_rows(inputs.ranges,read,publish)) {
                    out.complete=false;
                    return true;
                }
                for (auto [origin,n]:inputs.pairs) select(origin,n);
                return true;
            }
        }
    }
    unsigned count=0;
    std::optional<std::uint64_t> selected;
    bool low=false;
    std::uint32_t condition=0;
    std::array<IndexGuard,16> guards;
    unsigned filters=0;
    FixedIndexBits fixed;
    bool defined=false,byte_domain=false;
    for (unsigned n=0;n<32;++n) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        bool taken;
        if (defined && table) break;
        const bool bounded=table && count;
        if (!incoming(image,ip,taken,ins,ops,out,!bounded)) break;
        const auto m=ins.mnemonic;
        if (!defined && condition && (m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST) && index>=0 &&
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
        // Size-optimized code can materialize unrelated constants with
        // PUSH imm / POP reg even after the opcode and table are live.
        // Neither operation changes flags. Account for the implicit stack
        // pointer and the entire parent of a partial POP destination.
        if (m==ZYDIS_MNEMONIC_PUSH || m==ZYDIS_MNEMONIC_POP) {
            const auto needed=[&](int r) { return (!table && r==base) || (!defined && r==index); };
            if (needed(gpr(ZYDIS_REGISTER_RSP)) || (m==ZYDIS_MNEMONIC_POP &&
                (ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr(ops[0].reg.value)<0 ||
                 needed(gpr(ops[0].reg.value))))) {
                if (bounded) break;
                return false;
            }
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
        // Stores do not modify the index or base, and file-backed pointer
        // slots are accepted only in immutable sections. Explicit arithmetic
        // on an unrelated register (e.g. an interpreter PC) is harmless.
        if (m==ZYDIS_MNEMONIC_MOV && ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY) continue;
        if (!ins.operand_count_visible || ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
        const auto dst=gpr(ops[0].reg.value);
        if (dst<0) return false;
        if ((defined || dst!=index) && (table || dst!=base) &&
            (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_XOR ||
             m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_INC ||
             m==ZYDIS_MNEMONIC_DEC || m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD)) continue;
        if (ins.operand_count_visible<2) return false;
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
        // Optimizers also bound an index by construction, without a Jcc.
        // A sparse mask leaves holes. Stop comparing against earlier values
        // of this register once the defining operation has been reached.
        if (!defined && dst==index && ops[0].size>=32 && stride>=8 && (table || base!=index)) {
            const auto &src=ops[1];
            if (!count && m==ZYDIS_MNEMONIC_MOVZX && (src.size==8 || src.size==16) && stride==8) {
                // A byte interpreter often omits the compare entirely. Do
                // not infer the end of such a table by scanning for a null.
                selected=constant(image,ip,src,out);
                // A word can select one known slot too. Its width alone
                // never authorizes a scan of 65,536 adjacent pointers.
                if (src.size==16 && !selected) return false;
                byte_domain=!selected;
                // A guard immediately before zero extension constrains
                // the original byte, even when the destination is renamed.
                if (src.type==ZYDIS_OPERAND_TYPE_REGISTER && filters<guards.size()) {
                    auto before=ip;
                    bool branch;
                    ZydisDecodedInstruction check;
                    ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
                    if (incoming(image,before,branch,check,v,out) && flag_branch(check)) {
                        auto test=condition_set(check.opcode);
                        if (!branch) test=~test;
                        if (incoming(image,before,branch,check,v,out) && check.mnemonic==ZYDIS_MNEMONIC_CMP &&
                            v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && v[0].reg.value==src.reg.value &&
                            v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
                            guards[filters++]={v[1].imm.value.u,test,src.size,8,false,false};
                    }
                }
                count=1u<<src.size;
                defined=true;
                continue;
            }
            const bool zero=(m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) &&
                src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.reg.value==ops[0].reg.value;
            const bool mask=m==ZYDIS_MNEMONIC_AND && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && src.imm.value.u<256;
            const bool literal=m==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && src.imm.value.u<256;
            if (mask || literal || zero) {
                const auto bound=zero ? 1u : unsigned(src.imm.value.u)+1;
                count=count ? std::min(count,bound) : bound;
                fixed.producer(ins,ops);
                if (mask) {
                    if (auto input=constant(image,ip,ops[0],out)) selected=*input & src.imm.value.u;
                }
                if (selected && *selected>=count) return false;
                defined=true;
                continue;
            }
        }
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
            if (m==ZYDIS_MNEMONIC_MOV && ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && ops[0].size>=32) {
                table=image.from_va(ops[1].imm.value.u);
                if (!table) return false;
            } else if (ops[0].size!=64) return false;
            else if (copy) base=gpr(ops[1].reg.value);
            else {
                const auto addr=static_address(image,ip,ins,ops[1]);
                if (!addr) return false;
                if (m==ZYDIS_MNEMONIC_LEA) table=addr;
                else if (m==ZYDIS_MNEMONIC_MOV) table=slots.mapped(*addr);
                if (!table) return false;
            }
        }
        if (!count && dst==index) {
            if (!copy || ops[0].size<32) return false;
            low |= ops[0].size==32;
            index=gpr(ops[1].reg.value);
        }
        if (!table && !defined && base==index) return false;
    }
    if (!table || !count || stride<8) return false;
    const auto first=std::int64_t(*table)+field;
    if (byte_domain) {
        // Prove the entire byte domain before publishing even one edge.
        // A few adjacent pointers alone are insufficient evidence.
        if (first<0 || first>=image.pe.image_size) return false;
        const auto *cache=slots.byte_table(static_cast<std::uint32_t>(first));
        if (!cache) return false;
        if (!filters && out.values.empty()) {
            out.byte_table=cache->address;
            out.values.assign(cache->sorted.begin(),cache->sorted.begin()+cache->distinct);
            return true;
        }
        const auto &targets=cache->entries;
        for (unsigned i=0;i<targets.size();++i) {
            if (std::any_of(guards.begin(),guards.begin()+filters,[&](const auto &g){return !g.accepts(i,stride);}))
                continue;
            out.values.push_back(targets[i]);
            if (ranges && filters) ranges->emplace_back(i,targets[i]);
        }
        std::sort(out.values.begin(),out.values.end());
        out.values.erase(std::unique(out.values.begin(),out.values.end()),out.values.end());
        return true;
    }
    const auto begin=static_cast<unsigned>(selected.value_or(0));
    const auto existing=ranges ? ranges->size() : 0;
    bool valid=true;
    for (unsigned i=begin;i<(selected ? begin+1 : count);++i) {
        if ((i & fixed.mask)!=fixed.bits ||
            std::any_of(guards.begin(),guards.begin()+filters,[&](const auto &g){return !g.accepts(i,stride);}))
            continue;
        const auto address=first+stride*i;
        if (address<0 || address+8>image.pe.image_size) {
            valid=false;
            continue;
        }
        const auto target=slots.get(static_cast<std::uint32_t>(address));
        if (!target) valid=false;
        else {
            if (std::find(out.values.begin(),out.values.end(),*target)==out.values.end()) out.values.push_back(*target);
            if (ranges) ranges->emplace_back(i,*target);
        }
    }
    if (!valid) {
        // A partial range may contain unrelated adjacent pointers.
        // Retain independent edges, never expose it as a slot mapping.
        out.complete=false;
        if (ranges) ranges->resize(existing);
    }
    return true;
}

// Calculate the possible output flags of one instruction. Unmodified and
// unknown flags are free in the result. A caller can project out flags that
// a later instruction has already replaced by passing its live mask.
std::uint32_t TransferPaths::written_flags(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &ins,
        const ZydisDecodedOperand *operands,ZyanU32 live,TransferTargets &out) const {
    const auto &effects=*ins.cpu_flags;
    live&=effects.modified|effects.set_0|effects.set_1;
    const auto fixed=matching(live&(effects.set_0|effects.set_1),effects.set_1);
    if (!(effects.modified&live)) return fixed;
    const auto m=ins.mnemonic;
    const bool unary=m==ZYDIS_MNEMONIC_DEC || m==ZYDIS_MNEMONIC_INC;
    const bool test=m==ZYDIS_MNEMONIC_TEST;
    const bool bit_and=test || m==ZYDIS_MNEMONIC_AND;
    if ((!unary && !bit_and && m!=ZYDIS_MNEMONIC_CMP && m!=ZYDIS_MNEMONIC_SUB &&
         m!=ZYDIS_MNEMONIC_ADD && m!=ZYDIS_MNEMONIC_XOR && m!=ZYDIS_MNEMONIC_OR) ||
        ins.operand_count_visible!=(unary ? 1 : 2)) return fixed;
    const auto &lhs=operands[0];
    const unsigned width=lhs.size;
    if (width!=8 && width!=16 && width!=32 && width!=64) return fixed;
    const bool same=!unary && lhs.type==ZYDIS_OPERAND_TYPE_REGISTER &&
        operands[1].type==ZYDIS_OPERAND_TYPE_REGISTER && lhs.reg.value==operands[1].reg.value;
    if (same && (m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_XOR))
        return fixed&forget(known_flags(width,0,0,false),~live);
    const auto mask=value_mask(width);
    const auto b=unary ? std::optional<std::uint64_t>{1} :
        same && bit_and ? std::optional{mask} : constant(image,ip,operands[1],out);
    std::uint64_t allowed=mask;
    const auto a=b && (!bit_and || (*b&mask)) ? constant(image,ip,lhs,out,&allowed) : std::nullopt;
    std::uint32_t states=0;
    if (!a && b && (m==ZYDIS_MNEMONIC_CMP || test) && std::popcount(allowed)<=6) {
        // Keep holes in the small selector domain. The resulting set
        // can be tighter than the interval enclosing all alternatives.
        const IndexGuard cmp{*b,0,width,1,test,false};
        for (auto n=allowed;;n=(n-1)&allowed) {
            states|=cmp.state_bit(n,1);
            if (!n) break;
        }
    } else states=branch::operand_states(m,width,a,b,same,allowed);
    return fixed&forget(states,~live);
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
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!incoming(image,ip,taken,ins,ops,out)) return possible;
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
            possible &= written_flags(image,ip,ins,ops,changed,out);
            live &= ~changed;
            if (!live || !(possible&predicate) || !(possible&~predicate)) return possible;
        }
    }
    out.complete=false;
    return possible;
}

// On a merge, the nearest assignment can end the reverse walk before
// the branch which guards it. Check each arm independently before updating
// the target set. Never prune on a failed read or a depleted search budget.
template<class Edge>
bool TransferPaths::paths_to(const Image &image,std::uint32_t ip,TransferTargets &out,unsigned &fuel,Edge &&visit) const {
    const auto length=previous(ip);
    std::array<std::uint32_t,64> edges;
    unsigned n=0;
    const bool complete=predecessors(ip,[&](auto from){if (n<edges.size()) edges[n]=from; ++n;}) &&
                        n<=edges.size();
    if (!complete) {
        if (length) visit(ip-length,true,false);
        for (unsigned i=0;i<std::min<std::size_t>(n,edges.size());++i) visit(edges[i],false,false);
        return false;
    }
    auto inspect=[&](std::uint32_t at,bool taken,TransferTargets &effects) {
        ZydisDecodedInstruction ins;
        effects.depends_on(at);
        if (!intel_decoder().read(image.at(at,true),ins,nullptr)) return true;
        for (unsigned steps=0;steps<16;++steps) {
            if (flag_branch(ins)) {
                const auto mask=condition_set(ins.opcode^unsigned(!taken));
                return (flag_states(image,at,mask,effects)&mask)!=0;
            }
            if (!incoming(image,at,taken,ins,nullptr,effects)) break;
        }
        return true;
    };
    auto possible=[&](std::uint32_t at,bool taken) {
        if (n+unsigned(length!=0)<2 || !fuel) return true;
        --fuel;
        if (!decoded || !decoded->reuse) return inspect(at,taken,out);
        // This guard uses only the immutable incoming instructions and
        // the edge direction. Replay its coverage and charge every check.
        auto &guards=decoded->reuse->guards;
        auto &g=guards[(at^(at>>10)^unsigned(taken))&(guards.size()-1)];
        if (!g.ready || g.ip!=at || g.taken!=taken) {
            TransferTargets effects;
            const auto feasible=inspect(at,taken,effects);
            g={at,effects.first_page,effects.last_page,taken,feasible,effects.complete,true};
        }
        out.first_page=std::min(out.first_page,g.first_page);
        out.last_page=std::max(out.last_page,g.last_page);
        out.complete&=g.complete;
        return g.possible;
    };
    // Only a sole physical fall-through can pass an unchanged register
    // to another walk. An infeasible sibling still makes this a join.
    if (length && possible(ip-length,false)) visit(ip-length,true,!n);
    for (unsigned i=0;i<n;++i)
        if (possible(edges[i],true)) visit(edges[i],false,false);
    return true;
}

// Trace the last full-width assignment to one mutable slot on each
// feasible path. Delay publishing any values until there is no remaining
// route through an unknown writer or the uninitialized function entry.
bool TransferPaths::stores(const Image &image,FilePointers &slots,std::uint32_t slot,std::uint32_t ip,
                           std::uint32_t flags,TransferTargets &out,std::vector<StoreDefinition> &defs,
                           bool *initial_blocked) const {
    using Base=ReturnedPointer::Base;
    struct Point { std::uint32_t ip,flags; PointerChoice choice; std::uint16_t link; };
    ProofQueue<Point,160,160,256> queue;
    unsigned calls=0,guards=32;
    bool failed=false;
    const auto block_initial=[&] { if (initial_blocked) *initial_blocked=true; };
    auto enqueue=[&](std::uint32_t at,std::uint32_t mask,PointerChoice choice={}) {
        if (mask && !queue.offer(at,mask,at^(at>>8),
            [&](const Point &s,auto){return s.choice==choice;},
            [&](auto flags,auto head){return Point{at,flags,choice,head};})) {failed=true;block_initial();}
    };
    enqueue(ip,flags);
    while (const auto *current=queue.next()) {
        const auto &point=*current;
        auto emit=[&](std::uint32_t at,std::uint32_t mask,ReturnedPointer value) {
            block_initial();
            if (defs.size()>=32) {failed=true;return;}
            if (point.choice.test!=UINT32_MAX) value.choice=point.choice;
            defs.push_back({at,mask,value});
        };
        out.depends_on(point.ip);
        if (root(point.ip)) {
            if (!initial_blocked) return false;
            failed=true;
            continue;
        }
        const auto visit=[&](const ProofEdge &edge) {
            if (failed && (!initial_blocked || *initial_blocked)) return;
            const auto before=edge.ip,mask=edge.flags;
            const auto &ins=edge.at.ins;
            const auto &ops=edge.at.ops;
            const auto cat=ins.meta.category;
            if (cat==ZYDIS_CATEGORY_CALL) {
                if (!ins.raw.imm[0].is_relative || ++calls>8) {failed=true;return;}
                PointerReturns effect;
                StoreQuery key{.slot=slot,.observed_write=initial_blocked};
                auto input=[&](const auto &base,unsigned width){return argument(image,before,base,width,out);};
                const bool known=pointer_returns(image,slots,before,ins,out,effect,input,false,&key);
                if (effect.count) block_initial();
                if (!known) {failed=true;return;}
                for (unsigned i=0;i<effect.count;++i) emit(before,UINT32_MAX,effect.values[i]);
                if (effect.optional)
                    enqueue(before,UINT32_MAX,point.choice.test==UINT32_MAX ? effect.passthrough : point.choice);
                return;
            }
            if (cat==ZYDIS_CATEGORY_INTERRUPT || cat==ZYDIS_CATEGORY_SYSCALL || cat==ZYDIS_CATEGORY_SYSTEM ||
                cat==ZYDIS_CATEGORY_SYSRET || cat==ZYDIS_CATEGORY_RET) {failed=true;return;}
            for (unsigned i=0;i<ins.operand_count;++i) {
                const auto &v=ops[i];
                if (initial_blocked && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) && unknown_frame_write(ins,ops,v)) {
                    failed=true;block_initial();return;
                }
                if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                if (!v.size || (v.size&7) || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM) {failed=true;block_initial();return;}
                if (frame_slot(v,ins.address_width) && v.mem.base==ZYDIS_REGISTER_RSP) continue;
                auto target=static_address(image,before,ins,v);
                if (!target && ins.address_width==64 && v.mem.index==ZYDIS_REGISTER_NONE &&
                    v.mem.segment!=ZYDIS_REGISTER_FS && v.mem.segment!=ZYDIS_REGISTER_GS && gpr(v.mem.base)>=0) {
                    ZydisDecodedOperand base{};
                    base.type=ZYDIS_OPERAND_TYPE_REGISTER;
                    base.reg.value=v.mem.base;
                    base.size=64;
                    if (auto va=constant(image,before,base,out)) target=image.from_va(*va+v.mem.disp.value);
                }
                if (!target) {failed=true;block_initial();return;}
                if (std::uint64_t(*target)+v.size/8<=slot || std::uint64_t(slot)+8<=*target) continue;
                block_initial();
                if (i || ins.mnemonic!=ZYDIS_MNEMONIC_MOV || !(v.actions&ZYDIS_OPERAND_ACTION_WRITE) ||
                    v.size!=64 || *target!=slot) {failed=true;return;}
                const auto &src=ops[1];
                if (src.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr(src.reg.value)>=0 && src.reg.value!=ZYDIS_REGISTER_RSP)
                    emit(before,mask,{Base::Input,static_cast<unsigned>(gpr(src.reg.value))});
                else if (src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
                    emit(before,mask,{Base::Literal,0,0,src.imm.value.u});
                else failed=true;
                return;
            }
            enqueue(before,mask,point.choice);
        };
        proof_inputs(image,point,out,&guards,visit,[&]{failed=true;block_initial();});
        if (failed && (!initial_blocked || *initial_blocked)) return false;
    }
    return !failed && !defs.empty();
}

bool TransferPaths::permits_initial_pointer(const Image &image,FilePointers &slots,std::uint32_t slot,
                                           std::uint32_t before) const {
    bool blocked=false;
    TransferTargets history;
    std::vector<StoreDefinition> definitions;
    stores(image,slots,slot,before,UINT32_MAX,history,definitions,&blocked);
    return !blocked;
}

std::optional<std::uint32_t> TransferPaths::installed_pointer(const Image &image,FilePointers &slots,
                                                              std::uint32_t slot,std::uint32_t before) const {
    TransferTargets proof;
    std::vector<StoreDefinition> definitions;
    if (!slots.writable(slot) || !stores(image,slots,slot,before,UINT32_MAX,proof,definitions) ||
        !proof.complete || definitions.size()!=1) return {};
    const auto &[ip,flags,value]=definitions.front();
    if (value.depth) return {};
    if (value.base==ReturnedPointer::Base::Literal) return image.from_va(value.literal+value.offset[0]);
    if (value.base==ReturnedPointer::Base::Input)
        if (const auto base=exact_register(image,ip,value.reg)) return image.from_va(*base+value.offset[0]);
    return {};
}

// Express the helper's incoming registers in the caller's stack frame.
// Follow only full pointer copies and constant offsets. An unrecognized
// instruction ends the prefix, leaving any unproven registers unknown.
std::array<std::int64_t,16> TransferPaths::stack_inputs(const Image &image,std::uint32_t ip,
                                                       TransferTargets &out,unsigned *work,bool *escaped,int anchor) const {
    constexpr int memory=16;
    struct Copy { int dst,src; std::int64_t offset; unsigned bytes=0; };
    std::array<Copy,TransferBudget::frame_copy_instructions> copies;
    unsigned size=0;
    for (unsigned n=0;n<copies.size();++n) {
        if (work) {
            if (!*work) break;
            --*work;
        }
        bool taken;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!incoming(image,ip,taken,ins,v,out)) break;
        if (work && (!image.readonly_section(ip,ins.length,true) || !image.loader_unchanged(ip,ins.length))) break;
        const auto m=ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST ||
            flag_branch(ins) || (m==ZYDIS_MNEMONIC_JMP && ins.raw.imm[0].is_relative)) continue;
        if (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_LEA && m!=ZYDIS_MNEMONIC_MOVZX &&
            m!=ZYDIS_MNEMONIC_XOR && m!=ZYDIS_MNEMONIC_ADD && m!=ZYDIS_MNEMONIC_SUB &&
            m!=ZYDIS_MNEMONIC_AND && m!=ZYDIS_MNEMONIC_OR) {
            // A barrier to a value proof need not hide an earlier
            // address in an untouched register. Include implicit kills.
            if (!work || instruction_flow(ins,image.pe.subsystem)!=Flow::Next ||
                ins.meta.category==ZYDIS_CATEGORY_SYSTEM || ins.meta.category==ZYDIS_CATEGORY_SYSCALL ||
                ins.meta.category==ZYDIS_CATEGORY_INTERRUPT) break;
            MicroInstruction full;
            if (!intel_decoder().read_data(image.at(ip,true),full.ins,full.op) || full.ins.length!=ins.length) break;
            const MicroOp op{&full.ins,{full.op,full.ins.operand_count}};
            const auto regs=op.gprs();
            if (regs.written&((1u<<4)|(1u<<anchor))) break;
            copies[size++]={-1,int(regs.read),regs.written,unsigned(op.memory().writes)};
            continue;
        }
        const auto slot=[&](const auto &op) {
            return frame_slot(op,ins.address_width) && op.mem.base==ZYDIS_REGISTER_RSP;
        };
        if (v[0].type==ZYDIS_OPERAND_TYPE_MEMORY) {
            const auto width=slot(v[0]) && !(v[0].size%8) ? v[0].size/8u : 0u;
            const int src=v[0].size==64 && m==ZYDIS_MNEMONIC_MOV && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER ?
                gpr(v[1].reg.value) : -1;
            copies[size++]={memory,src,v[0].mem.disp.value,width};
            continue;
        }
        if (v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
        const auto dst=gpr(v[0].reg.value);
        if (dst==4 || dst==anchor) break;
        if (dst<0) continue;
        Copy op{dst,-1,0};
        if (v[0].size==64) {
            if (m==ZYDIS_MNEMONIC_MOV && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER)
                op.src=gpr(v[1].reg.value);
            else if (m==ZYDIS_MNEMONIC_MOV && slot(v[1]))
                op={dst,memory,v[1].mem.disp.value};
            else if (m==ZYDIS_MNEMONIC_LEA && ins.address_width==64 && v[1].mem.index==ZYDIS_REGISTER_NONE)
                op={dst,gpr(v[1].mem.base),v[1].mem.disp.value};
            else if ((m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_ADD) && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
                op={dst,dst,m==ZYDIS_MNEMONIC_SUB ? -v[1].imm.value.s : v[1].imm.value.s};
        }
        copies[size++]=op;
    }
    std::array<std::int64_t,16> offsets;
    offsets.fill(INT64_MIN);
    offsets[anchor]=0;
    std::optional<PointerSpills<std::optional<std::int64_t>>> spills;
    while (size) {
        const auto [dst,src,delta,width]=copies[--size];
        if (dst<0) {
            for (unsigned id=0;id<offsets.size();++id) {
                if ((src&(1u<<id)) && offsets[id]!=INT64_MIN && escaped) *escaped=true;
                if (delta&(1u<<id)) offsets[id]=INT64_MIN;
            }
            if (width) spills.reset();
        } else if (dst==memory) {
            const bool local=src>=0 && offsets[src]!=INT64_MIN;
            if (local && escaped) *escaped=true;
            if (!width) spills.reset();
            else if (local) {
                if (!spills) spills.emplace();
                spills->store({delta,width},true,offsets[src]);
            } else if (spills) spills->store({delta,width},false);
        } else if (src==memory) offsets[dst]=spills ? spills->load(delta).value_or(INT64_MIN) : INT64_MIN;
        else offsets[dst]=src>=0 && offsets[src]!=INT64_MIN ? offsets[src]+delta : INT64_MIN;
    }
    return offsets;
}

// Is the tracked value also the first argument of this call? Only
// straight-line copies establish identity with the incoming receiver.
bool TransferPaths::same_receiver(const Image &image,std::uint32_t ip,ZydisRegister saved,TransferTargets &out) const {
    int arg=image.sysv_abi() ? 7 : 1,copy=gpr(saved);
    for (unsigned n=0;n<16;++n) {
        bool taken;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!incoming(image,ip,taken,ins,ops,out)) return false;
        const auto m=ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST ||
            flag_branch(ins) || (m==ZYDIS_MNEMONIC_JMP && ins.raw.imm[0].is_relative)) continue;
        if (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_LEA && m!=ZYDIS_MNEMONIC_MOVZX &&
            m!=ZYDIS_MNEMONIC_XOR && m!=ZYDIS_MNEMONIC_ADD && m!=ZYDIS_MNEMONIC_SUB &&
            m!=ZYDIS_MNEMONIC_AND && m!=ZYDIS_MNEMONIC_OR) return false;
        if (ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
        const int dst=gpr(ops[0].reg.value);
        if (dst!=arg && dst!=copy) continue;
        if (ops[0].size!=64) return false;
        int source=-1;
        if (m==ZYDIS_MNEMONIC_MOV && ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER)
            source=gpr(ops[1].reg.value);
        else if (m==ZYDIS_MNEMONIC_LEA && ins.address_width==64 && !ops[1].mem.disp.value &&
                 ops[1].mem.index==ZYDIS_REGISTER_NONE) source=gpr(ops[1].mem.base);
        if (source<0 || source==4) return false;
        (dst==arg ? arg : copy)=source;
        if (arg==copy) return true;
    }
    return false;
}

// Recover a literal held in a callee-saved register across a diamond.
// Used only for excluding a candidate, never to add an edge across a call.
static std::uint32_t preserved_comparison(const TransferPaths &paths,const Image &image,std::uint32_t ip,int reg) {
    const auto name=ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,static_cast<ZyanU8>(reg));
    if (!nonvolatile_gpr(name,image.sysv_abi())) return 0;
    std::array<std::uint32_t,128> work{ip};
    unsigned end=1;
    std::uint32_t result=0;
    for (unsigned pos=0;pos<end;++pos) {
        const auto at=work[pos];
        if (paths.root(at)) return 0;
        bool found=false,failed=false;
        auto check=[&](std::uint32_t before) {
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
            if (!intel_decoder().read_data_selected(image.at(before,true),ins,args)) {failed=true;return;}
            found=true;
            const auto category=ins.meta.category;
            if (category==ZYDIS_CATEGORY_INTERRUPT || category==ZYDIS_CATEGORY_SYSCALL ||
                category==ZYDIS_CATEGORY_SYSTEM || category==ZYDIS_CATEGORY_SYSRET || category==ZYDIS_CATEGORY_RET ||
                (category==ZYDIS_CATEGORY_CALL && image.go_code(before))) {failed=true;return;}
            for (unsigned i=0;i<ins.operand_count;++i) {
                const auto &v=args[i];
                if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr(v.reg.value)!=reg ||
                    !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                if (i || ins.mnemonic!=ZYDIS_MNEMONIC_LEA || ins.address_width!=64 || v.size!=64) {failed=true;return;}
                const auto target=static_address(image,before,ins,args[1]);
                if (!target || image.at(*target,true).empty() || (result && result!=*target)) failed=true;
                else result=*target;
                return;
            }
            if (std::find(work.begin(),work.begin()+end,before)==work.begin()+end) {
                if (end==work.size()) failed=true;
                else work[end++]=before;
            }
        };
        if (const auto len=paths.previous(at)) check(at-len);
        if (!paths.predecessors(at,check) || !found || failed) return 0;
    }
    return result;
}

// Trace only a unique successor of a pointer comparison. Optimizers often
// inline the normal implementation and leave a tail jump for overrides.
// On that edge the address just compared is precisely the wrong candidate.
void TransferPaths::compared_target(const Image &image,std::uint32_t site,int reg,
                            TransferTargets &out,DispatchInput *info) const {
    auto ip=site;
    bool branch=false,equal=false;
    int other=-1;
    TransferTargets trace;
    for (unsigned n=0;n<32;++n) {
        bool taken;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
        if (!incoming(image,ip,taken,ins,nullptr,trace) || !trace.complete ||
            !intel_decoder().read_data(image.at(ip,true),ins,args)) return;
        const auto m=ins.mnemonic;
        if (flag_branch(ins)) {
            if (branch || (m!=ZYDIS_MNEMONIC_JZ && m!=ZYDIS_MNEMONIC_JNZ)) return;
            branch=true;
            equal=taken==(m==ZYDIS_MNEMONIC_JZ);
            if (!equal && !info) return;
            if (!equal && ins.raw.imm[0].is_relative) {
                // The normal implementation may have been inlined. Save
                // the other successor, never the implementation's address.
                const auto arm=std::int64_t(ip)+ins.length+(taken ? 0 : ins.raw.imm[0].value.s);
                if (arm>0 && arm<image.pe.image_size) {
                    info->guard=ip;
                    info->equal_arm=static_cast<std::uint32_t>(arm);
                }
            }
            continue;
        }
        if (m==ZYDIS_MNEMONIC_JMP && ins.raw.imm[0].is_relative) continue;
        if (branch && other<0 && m==ZYDIS_MNEMONIC_CMP) {
            if (!equal && info && args[0].size==64 && args[1].size==64) {
                for (unsigned i=0;i<2;++i) {
                    if (args[i].type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr(args[i].reg.value)!=reg ||
                        args[1-i].type!=ZYDIS_OPERAND_TYPE_MEMORY) continue;
                    // A memory operand may compare against an interposable
                    // implementation. Never mark it an unconditional edge.
                    info->compared=true;
                    if (!image.is_elf()) return;
                    const auto word=static_address(image,ip,ins,args[1-i]);
                    if (!word) return;
                    const auto *slot=elf_class_binding(image,*word);
                    if (slot && (slot->kind==ElfClassBinding::GlobalMethod || slot->kind==ElfClassBinding::Method)) {
                        info->excluded=slot->target;
                        info->local_comparison=true;
                    }
                    return;
                }
            }
            if (args[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || args[1].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                args[0].size!=64 || args[1].size!=64) return;
            const auto a=gpr(args[0].reg.value),b=gpr(args[1].reg.value);
            other=a==reg ? b : b==reg ? a : -1;
            if (other<0 || other==reg) return;
            if (!equal && info) {
                info->compared=true;
                if (const auto value=preserved_comparison(*this,image,ip,other)) {
                    info->excluded=value;
                    info->abi_exclusion=true;
                    return;
                }
            }
            continue;
        }
        if (other<0 && branch && ins.cpu_flags) {
            const auto &f=*ins.cpu_flags;
            if ((f.modified|f.set_0|f.set_1|f.undefined)&ZYDIS_CPUFLAG_ZF) return;
        }
        if (m!=ZYDIS_MNEMONIC_LEA && m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_ADD &&
            m!=ZYDIS_MNEMONIC_SUB && m!=ZYDIS_MNEMONIC_POP && m!=ZYDIS_MNEMONIC_NOP &&
            !(other>=0 && (m==ZYDIS_MNEMONIC_TEST || m==ZYDIS_MNEMONIC_CMP ||
                           m==ZYDIS_MNEMONIC_CMOVZ || m==ZYDIS_MNEMONIC_CMOVNZ))) return;
        for (unsigned j=0;j<ins.operand_count;++j) {
            const auto &v=args[j];
            if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) ||
                gpr(v.reg.value)!=(other<0 ? reg : other)) continue;
            if (j || m!=ZYDIS_MNEMONIC_LEA || v.size!=64 || other<0 || ins.address_width!=64) return;
            const auto target=static_address(image,ip,ins,args[1]);
            if (!target || image.at(*target,true).empty()) return;
            out.depends_on(ip);
            if (equal) {
                out.values.push_back(*target);
                out.complete=true;
            } else info->excluded=*target;
            return;
        }
    }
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
    if (input.table) {
        paths.revision=version;
        paths.enters=[this](auto ip,auto start,auto end) {
            bool other=false;
            return !predecessors(ip,[&](auto from){other|=from<start || from>=end;},1024) || other;
        };
    }
    return paths.resolve(image,slots,site,input);
}

std::optional<ZydisDecodedOperand> TransferPaths::outgoing_store(const Image &image,std::uint32_t &site,
        std::int64_t begin,unsigned width,TransferTargets &out) const {
    // Check the last defining write to the caller's outgoing argument.
    // No inferred ABI offsets, writes through aliases, calls or stack
    // adjustments are allowed between that store and this call.
    for (unsigned i=0;i<32;++i) {
        bool taken;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!incoming(image,site,taken,ins,ops,out)) return {};
        const auto m=ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST ||
            flag_branch(ins) || (m==ZYDIS_MNEMONIC_JMP && ins.raw.imm[0].is_relative)) continue;
        if (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_LEA && m!=ZYDIS_MNEMONIC_XOR &&
            m!=ZYDIS_MNEMONIC_MOVZX && m!=ZYDIS_MNEMONIC_SUB && m!=ZYDIS_MNEMONIC_ADD) return {};
        const auto &v=ops[0];
        if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            if (gpr(v.reg.value)==4) return {};
            continue;
        }
        if (!frame_slot(v,ins.address_width) || v.mem.base!=ZYDIS_REGISTER_RSP) return {};
        const auto at=v.mem.disp.value;
        if (at+v.size/8<=begin || at>=begin+width/8) continue;
        if (at!=begin || v.size<width || m!=ZYDIS_MNEMONIC_MOV) return {};
        return ops[1];
    }
    return {};
}

std::optional<std::uint64_t> TransferPaths::argument(const Image &image,std::uint32_t site,
                                                     const ReturnedPointer &base,unsigned width,TransferTargets &out) const {
    if (base.base==ReturnedPointer::Base::Argument) {
        const auto src=outgoing_store(image,site,static_cast<std::int64_t>(base.literal),width,out);
        if (!src) return {};
        if (auto value=constant(image,site,*src,out)) return *value&value_mask(width);
        return {};
    }
    const auto n=base.reg;
    ZydisDecodedOperand arg{};
    arg.type=ZYDIS_OPERAND_TYPE_REGISTER;
    arg.size=static_cast<ZyanU16>(width);
    arg.reg.value=ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,static_cast<ZyanU8>(n));
    return constant(image,site,arg,out);
}

// Carry the caller's predicates into a wrapper with an unbounded
// relative dispatch. A bit-test bounds the residue only, not the integer.
// These rows never become unconditional edges of the callee.
std::string TransferPaths::guarded_callback(const Image &image,FilePointers &slots,std::uint32_t site,
        const ReturnedPointer &selector,std::uint32_t base,std::uint32_t jump,CallCases *cases) const {
    const auto fn=image.function_range(jump);
    if (!fn || !base || selector.reg>=16) return {};
    ZydisDecodedInstruction dispatch;
    if (!intel_decoder().read(image.at(jump,true),dispatch,nullptr) ||
        dispatch.length>fn->second-jump) return {};
    TransferTargets out;
    const auto width=selector.input_bits;
    int reg=static_cast<int>(selector.reg);
    unsigned shown=width;
    unsigned copied=64;
    if (reg==4) {
        const auto src=outgoing_store(image,site,static_cast<std::int64_t>(selector.literal),width,out);
        if (!src || src->type!=ZYDIS_OPERAND_TYPE_REGISTER || high_byte(src->reg.value)) return {};
        reg=gpr(src->reg.value);
        if (reg<0 || reg==4) return {};
        copied=src->size;
    }
    struct Rule {
        IndexGuard guard;
        bool bits=false;
        std::uint64_t adjustment=0;
        bool accepts(std::uint64_t value) const {
            if (!bits) return guard.accepts(value+adjustment,1);
            const auto bit=(guard.operand>>(value&(guard.width-1)))&1;
            return (guard.conditions & (bit ? cf : ~cf))!=0;
        }
    };
    std::array<Rule,4> rules;
    unsigned count=0;
    auto flags=UINT32_MAX;
    auto upper=value_mask(width);
    std::uint64_t lower=0,allowed=UINT64_MAX;
    std::optional<std::uint64_t> signed_ceiling;
    auto field=static_cast<std::int64_t>(selector.literal);
    bool object=selector.member;
    for (unsigned n=0;n<40 && count<rules.size();++n) {
        bool taken;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
        if (!incoming(image,site,taken,ins,nullptr,out) ||
            !intel_decoder().read_data(image.at(site,true),ins,v)) break;
        if (flag_branch(ins)) {
            const auto yes=condition_set(ins.opcode);
            flags&=taken ? yes : ~yes;
            if (!flags) return {};
            continue;
        }
        const auto m=ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_JMP && ins.raw.imm[0].is_relative) continue;
        if (ins.meta.category==ZYDIS_CATEGORY_CALL || terminal_instruction(ins,image.pe.subsystem) ||
            ins.meta.category==ZYDIS_CATEGORY_SYSCALL || ins.meta.category==ZYDIS_CATEGORY_INTERRUPT ||
            ins.meta.category==ZYDIS_CATEGORY_SYSTEM) break;
        const auto &a=v[0],&b=v[1];
        auto member=[&](const auto &op) {
            return op.type==ZYDIS_OPERAND_TYPE_MEMORY && ins.address_width==64 &&
                   op.mem.segment!=ZYDIS_REGISTER_FS && op.mem.segment!=ZYDIS_REGISTER_GS &&
                   op.mem.index==ZYDIS_REGISTER_NONE && gpr(op.mem.base)==reg;
        };
        auto matches=[&](const auto &op) {
            if (object) return member(op) && op.mem.disp.value==field && op.size==width;
            return op.type==ZYDIS_OPERAND_TYPE_REGISTER && !high_byte(op.reg.value) && gpr(op.reg.value)==reg;
        };
        // A field is an input at the call. Earlier guards or definitions
        // constrain it only across a path free of possible aliasing stores.
        if (object) {
            bool barrier=false;
            for (unsigned i=0;i<ins.operand_count;++i) {
                const auto &op=v[i];
                if (op.type!=ZYDIS_OPERAND_TYPE_MEMORY || !(op.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                if (member(op) && op.size && (op.mem.disp.value>=field+width/8 ||
                    op.mem.disp.value+(op.size+7)/8<=field)) continue;
                barrier=true;
                if (i || m!=ZYDIS_MNEMONIC_MOV || ins.operand_count_visible!=2 || !member(a) ||
                    a.mem.disp.value!=field || a.size<width) break;
                if (b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                    const auto value=b.imm.value.u&value_mask(width);
                    lower=std::max(lower,value);
                    upper=std::min(upper,value);
                } else if (b.type==ZYDIS_OPERAND_TYPE_REGISTER && !high_byte(b.reg.value)) {
                    const auto src=gpr(b.reg.value);
                    if (src<0 || src==4) break;
                    if (const auto value=constant(image,site,b,out)) {
                        lower=std::max(lower,*value&value_mask(width));
                        upper=std::min(upper,*value&value_mask(width));
                    } else {
                        object=false;
                        reg=src;
                        copied=width;
                        barrier=false;
                    }
                }
                break;
            }
            if (barrier) break;
            if (!object) continue;
        }
        if (flags!=UINT32_MAX && ins.cpu_flags) {
            const auto &f=*ins.cpu_flags;
            const auto changed=f.modified|f.set_0|f.set_1|f.undefined;
            const auto required=forget(flags,~changed);
            // GCC often tests (tag - first) in a temporary, then calls
            // with the original object. Link that test to the actual field
            // only if neither the receiver nor memory could have changed.
            auto compared_input=[&]() -> std::optional<std::uint64_t> {
                if (matches(a)) return 0;
                if (a.type!=ZYDIS_OPERAND_TYPE_REGISTER || (a.size!=32 && a.size!=64) ||
                    (!object && a.size!=width)) return {};
                int tmp=gpr(a.reg.value);
                if (tmp<0 || tmp==reg || tmp==4) return {};
                std::uint64_t add=0;
                auto cursor=site;
                TransferTargets local;
                for (unsigned step=0;step<10;++step) {
                    ZydisDecodedInstruction inst;
                    ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
                    bool edge;
                    if (!incoming(image,cursor,edge,inst,nullptr,local) || edge ||
                        !intel_decoder().read_data(image.at(cursor,true),inst,args) ||
                        inst.meta.category==ZYDIS_CATEGORY_CALL || inst.meta.category==ZYDIS_CATEGORY_INTERRUPT ||
                        inst.meta.category==ZYDIS_CATEGORY_SYSCALL || inst.meta.category==ZYDIS_CATEGORY_SYSTEM ||
                        terminal_instruction(inst,image.pe.subsystem)) return {};
                    bool defines=false;
                    for (unsigned i=0;i<inst.operand_count;++i) {
                        const auto &op=args[i];
                        if (!(op.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                        if (object && op.type==ZYDIS_OPERAND_TYPE_MEMORY) return {};
                        if (op.type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
                        const auto dst=gpr(op.reg.value);
                        if (dst==reg) return {};
                        if (dst!=tmp) continue;
                        if (i || op.size!=a.size) return {};
                        defines=true;
                    }
                    if (!defines) continue;
                    const auto &src=args[1];
                    if (inst.operand_count_visible!=2) return {};
                    const auto op=inst.mnemonic;
                    if ((op==ZYDIS_MNEMONIC_SUB || op==ZYDIS_MNEMONIC_ADD) &&
                        src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                        add+=op==ZYDIS_MNEMONIC_ADD ? src.imm.value.u : 0-src.imm.value.u;
                        continue;
                    }
                    if ((op==ZYDIS_MNEMONIC_MOV || (object && op==ZYDIS_MNEMONIC_MOVZX)) && matches(src))
                        return add&value_mask(a.size);
                    if (op==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_REGISTER)
                        tmp=gpr(src.reg.value);
                    else if (op==ZYDIS_MNEMONIC_LEA && inst.address_width==64 &&
                             src.mem.index==ZYDIS_REGISTER_NONE) {
                        add+=src.mem.disp.value;
                        tmp=gpr(src.mem.base);
                        if (!object && tmp==reg) return add&value_mask(a.size);
                    } else return {};
                    if (tmp<0 || tmp==4 || tmp==reg) return {};
                }
                return {};
            };
            const auto adjusted=required!=UINT32_MAX && ins.operand_count_visible==2 && a.size<=copied &&
                (m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST) ? compared_input() : std::nullopt;
            if (adjusted) {
                const bool test=m==ZYDIS_MNEMONIC_TEST;
                const bool same=test && a.type==ZYDIS_OPERAND_TYPE_REGISTER && b.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                                a.reg.value==b.reg.value;
                const auto rhs=same ? std::optional<std::uint64_t>{value_mask(a.size)} : constant(image,site,b,out);
                if (rhs) {
                    // If the callee reads DX while the caller tested EDX,
                    // give examples for that full EDX, without inferring
                    // that other values sharing the low word are excluded.
                    if (!object) shown=std::max<unsigned>(shown,a.size);
                    const auto k=*rhs&value_mask(a.size);
                    rules[count++]={{k,required,a.size,1,test,false},false,*adjusted};
                    if (!test && *adjusted && !(required&~(cf|zf))) {
                        // Keep a wrapped interval as a predicate. A single
                        // unsigned [lo,hi] would otherwise drop one side.
                        const auto mask=value_mask(a.size);
                        if (!(required&zf) && !k) return {};
                        const auto lo=((required==zf ? k : 0)-*adjusted)&mask;
                        const auto hi=(k-(!(required&zf) ? 1 : 0)-*adjusted)&mask;
                        if (lo<=hi && width<=a.size) {
                            lower=std::max(lower,lo);
                            upper=std::min(upper,hi);
                        }
                    }
                    if (!test && !*adjusted && a.size<width && upper<=value_mask(a.size) && !(required&~(cf|zf)))
                        upper=std::min(upper,k);
                    if (!test && !*adjusted && a.size==width) {
                        // Intersect unsigned intervals before applying the callee's
                        // bias. Signed bounds cover a single positive interval only
                        // once the sign bit has been excluded.
                        if (!(required&~(cf|zf))) {
                            if (!(required&zf) && !k) return {};
                            upper=std::min(upper,k-(!(required&zf) ? 1 : 0));
                        }
                        if (!(required&cf)) {
                            if (!(required&zf) && k==value_mask(width)) return {};
                            lower=std::max(lower,k+(!(required&zf) ? 1 : 0));
                        }
                        const auto sign=UINT64_C(1)<<(width-1);
                        if (k<sign && !(required&(sf^of))) {
                            lower=std::max(lower,k+(!(required&zf) ? 1 : 0));
                            upper=std::min(upper,sign-1);
                        }
                        if (k<sign && !(required&~((sf^of)|zf)) && (k || (required&zf))) {
                            const auto hi=k-(!(required&zf) ? 1 : 0);
                            signed_ceiling=std::min(signed_ceiling.value_or(hi),hi);
                        }
                    }
                }
            } else if ((required==cf || required==~cf) && m==ZYDIS_MNEMONIC_BT &&
                       a.type==ZYDIS_OPERAND_TYPE_REGISTER && matches(b) && (a.size==16 || a.size==32 || a.size==64)) {
                if (auto bits=constant(image,site,a,out)) rules[count++]={{*bits,required,a.size,1,false,false},true};
            }
            flags=forget(flags,changed);
        }
        unsigned i=0;
        while (i<ins.operand_count && (!(v[i].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) ||
               v[i].type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr(v[i].reg.value)!=reg)) ++i;
        if (i==ins.operand_count) continue;
        if (object) {
            if (i || ins.operand_count_visible!=2 || a.size!=64) break;
            if (m==ZYDIS_MNEMONIC_MOV && b.type==ZYDIS_OPERAND_TYPE_REGISTER && b.size==64)
                reg=gpr(b.reg.value);
            else if (m==ZYDIS_MNEMONIC_LEA && b.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                     ins.address_width==64 && b.mem.index==ZYDIS_REGISTER_NONE) {
                reg=gpr(b.mem.base);
                field+=b.mem.disp.value;
            } else break;
            if (reg<0 || reg==4) break;
            continue;
        }
        if (i || ins.operand_count_visible!=2 || (a.size<width && a.size!=32) || !matches(a)) break;
        if (m==ZYDIS_MNEMONIC_MOVZX && (b.size==8 || b.size==16)) {
            allowed&=value_mask(b.size);
            upper=std::min(upper,allowed);
            if (b.type!=ZYDIS_OPERAND_TYPE_REGISTER || high_byte(b.reg.value)) break;
            copied=std::min<unsigned>(copied,b.size);
            reg=gpr(b.reg.value);
            if (reg<0 || reg==4) break;
            continue;
        }
        if (m==ZYDIS_MNEMONIC_AND && b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            allowed&=b.imm.value.u&value_mask(a.size);
            upper=std::min(upper,allowed);
            break;
        }
        if (m!=ZYDIS_MNEMONIC_MOV || b.type!=ZYDIS_OPERAND_TYPE_REGISTER || high_byte(b.reg.value)) break;
        copied=std::min<unsigned>(copied,b.size);
        reg=gpr(b.reg.value);
        if (reg<0 || reg==4) break;
    }
    if ((!count && allowed==UINT64_MAX && !selector.member) || !out.complete) return {};
    if (signed_ceiling && upper<(UINT64_C(1)<<(width-1))) upper=std::min(upper,*signed_ceiling);
    if (lower>upper) return {};
    const auto mask=value_mask(selector.wrap_bits);
    const auto delta=std::uint64_t(selector.offset[0])&mask;
    struct Row {std::uint64_t lo,hi;std::uint32_t target;};
    std::array<Row,4> groups;
    unsigned used=0;
    // Check each selected word against the original callee range. A valid
    // prefix is not a proof that more distant inputs are out of range.
    const auto first=(lower+delta)&mask,bound=(upper+delta)&mask;
    const bool bounded=upper-lower<relative_preview && first<=bound && bound-first==upper-lower &&
                       bound<=UINT32_MAX;
    const auto requested=cases ? cases->requested : std::nullopt;
    if (requested && *requested>value_mask(shown)) return {};
    // If the caller passed a wider value, filter that value with the
    // caller's comparisons, but truncate before computing the table index.
    const auto start=requested ? ((*requested&value_mask(width))+delta)&mask : bounded ? first : 0;
    if (start>UINT32_MAX) return {};
    auto end=requested ? start : bounded ? bound : relative_preview-1;
    bool partial=!bounded || shown>width;
    // For a bare forwarded field, use the callee's table boundary.
    // A checked caller or an explicit expression can name sparse rows
    // beyond a preview and must still be evaluated independently.
    std::array<std::uint32_t,relative_preview> prefix;
    const bool preview=!requested && !start && selector.member && !count && allowed==UINT64_MAX;
    if (preview) {
        unsigned n=0;
        for (;n<=end;++n) {
            const auto dest=conditional_target(image,slots,*fn,base,{},n);
            if (!dest || *dest<jump+dispatch.length) break;
            prefix[n]=*dest;
        }
        if (!n) return {};
        if (n>=4) n=relative_preview_slots(image,jump+dispatch.length,fn->second,base,n);
        if (!n) return {};
        partial|=n<=end;
        end=n-1;
    }
    for (auto pos=start;pos<=end;++pos) {
        const auto i=static_cast<std::uint32_t>(pos);
        const auto value=requested.value_or((i-delta)&mask);
        const auto narrowed=value&value_mask(width);
        if (narrowed<lower || narrowed>upper || (value&~allowed) || (!requested && value!=narrowed)) continue;
        if (std::any_of(rules.begin(),rules.begin()+count,[&](const auto &rule){return !rule.accepts(value);})) continue;
        const auto dest=preview ? std::optional{prefix[i]} : conditional_target(image,slots,*fn,base,{},i);
        if (!dest || *dest<jump+dispatch.length) {
            partial=true;
            // An unconstrained byte field is only a storage width.
            // Do not walk through a gap into another adjacent table.
            if (bounded && (count || allowed!=UINT64_MAX || lower==upper)) continue;
            break;
        }
        if (cases) {
            cases->rows.push_back({value,i,*dest});
            continue;
        }
        if (used && groups[used-1].target==*dest && value && groups[used-1].hi==value-1)
            groups[used-1].hi=value;
        else {
            if (used==groups.size()) {partial=true;break;}
            groups[used++]={value,value,*dest};
        }
    }
    if (cases ? cases->rows.empty() : !used) return {};
    auto number=[](std::uint64_t n) {return n<10 ? std::to_string(n) : "0x"+hex_rva(n);};
    std::string name;
    if (selector.member) {
        const auto base_reg=ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,static_cast<ZyanU8>(selector.reg));
        name="u"+std::to_string(width)+"["+ZydisRegisterGetString(base_reg);
        if (selector.literal) name+="+0x"+hex_rva(selector.literal);
        name+="]";
    } else if (selector.reg==4) name="u"+std::to_string(shown)+"[rsp+0x"+hex_rva(selector.literal)+"]";
    else if (shown==8 && selector.reg>=4) {
        // Encoded 8-bit ids include AH..BH before SPL.
        name=ZydisRegisterGetString(static_cast<ZydisRegister>(ZYDIS_REGISTER_SPL+selector.reg-4));
    } else {
        const auto cls=shown==64 ? ZYDIS_REGCLASS_GPR64 : shown==32 ? ZYDIS_REGCLASS_GPR32 :
                       shown==16 ? ZYDIS_REGCLASS_GPR16 : ZYDIS_REGCLASS_GPR8;
        name=ZydisRegisterGetString(ZydisRegisterEncode(cls,static_cast<ZyanU8>(selector.reg)));
    }
    if (cases) {
        cases->selector=std::move(name);
        cases->jump=jump;
        cases->partial=partial;
        return {};
    }
    std::string text="+0x"+hex_rva(jump)+" if "+name+"=";
    for (unsigned i=0;i<used;++i) {
        const auto &group=groups[i];
        if (i) text+=", ";
        text+=number(group.lo);
        if (group.lo!=group.hi) text+=".."+number(group.hi);
        text+=" => +0x"+hex_rva(group.target);
    }
    if (partial) text+=", ...";
    return text;
}

// A direct caller may close the first indirect dispatch in a wrapper.
// This evidence is scoped to that call, never added to a global xref.
std::string TransferPaths::callback(const Image &image,FilePointers &slots,std::uint32_t site,bool conditional_only,
                                    CallCases *cases,bool terminal,CallbackView view) const {
    ZydisDecodedInstruction ins;
    if (!intel_decoder().read(image.at(site,true),ins,nullptr) || ins.meta.category!=ZYDIS_CATEGORY_CALL) return {};
    if (!cases && !conditional_only && view==CallbackView::Targets) {
        const auto runtime=metadata::runtime_call(image,site,terminal);
        if (runtime) if (auto note=metadata::runtime_evidence(image,*this,site,runtime);!note.empty()) return note;
    }
    TransferTargets out;
    PointerReturns expressions;
    auto input=[&](const auto &n,unsigned width) { return argument(image,site,n,width,out); };
    if (!pointer_returns(image,slots,site,ins,out,expressions,input,true) || !out.complete) return {};
    if (!expressions.count && expressions.relative && expressions.values[0].base==ReturnedPointer::Base::Arm) {
        if (view==CallbackView::Tables || (cases && cases->callbacks_only)) return {};
        return guarded_callback(image,slots,site,expressions.values[0],expressions.relative,expressions.site,cases);
    }
    if (conditional_only || !expressions.count) return {};
    std::array<FixedTransferSlot,metadata::Budget::slot_witnesses> witnesses{};
    const bool display=!image.legacy_text && !cases;
    auto collect=[&](const PointerReturns &observed,std::vector<std::uint32_t> &targets,
                     std::span<FixedTransferSlot> fixed) {
        const auto add=[&](std::uint32_t target) {
            if (std::find(targets.begin(),targets.end(),target)!=targets.end()) return true;
            if (targets.size()==PointerReturns::preview_targets) return false;
            targets.push_back(target);
            return true;
        };
        for (unsigned i=0;i<observed.count;++i) {
            const auto &v=observed.values[i];
            // A folded lookup retains its own selector domain. Cases
            // describe direct caller inputs rather than that domain.
            if (cases && v.selected) return false;
            if (v.base==ReturnedPointer::Base::Literal && !v.depth) {
                const auto ip=image.from_va(v.literal);
                if (!v.selected || !ip || image.at(*ip,true).empty() || !add(*ip)) return false;
                continue;
            }
            PointerSource source{static_cast<int>(v.reg)};
            if (v.base==ReturnedPointer::Base::Argument)
                source={4,true,false,static_cast<std::int64_t>(v.literal)};
            auto expression=v;
            if (v.base==ReturnedPointer::Base::Literal) {
                const auto slot=image.from_va(v.literal+v.offset[0]);
                if (!slot || !slots.writable(*slot)) return false;
                source=PointerSource::global(*slot);
                for (unsigned i=0;i<v.depth;++i) expression.offset[i]=v.offset[i+1];
                --expression.depth;
            }
            auto proof=resolve(image,slots,site,source,nullptr,UINT32_MAX,nullptr,&expression,true,fixed);
            if (!proof.complete || proof.values.empty()) return false;
            for (auto target:proof.values) if (!add(target)) return false;
        }
        std::sort(targets.begin(),targets.end());
        return !targets.empty();
    };
    if (!collect(expressions,out.values,display ? std::span<FixedTransferSlot>(witnesses) :
                                                 std::span<FixedTransferSlot>{})) return {};
    if (cases) {
        cases->callback=true;
        cases->optional=expressions.optional;
        cases->jump=expressions.site;
        for (auto target:out.values)
            if (!cases->requested || *cases->requested==target) cases->rows.push_back({target,0,target});
        return {};
    }
    const auto targets_text=[](std::span<const std::uint32_t> targets) {
        std::string text;
        for (const auto target:targets) {
            if (!text.empty()) text+=", ";
            text+="+0x"+hex_rva(target);
        }
        return text;
    };
    const auto observed_slots=[](std::span<const std::uint32_t> targets,std::span<const FixedTransferSlot> fixed) {
        return std::ranges::all_of(targets,[&](auto target) {
            return std::ranges::any_of(fixed,[&](const auto &slot){return slot.base && slot.target==target;});
        });
    };
    auto tables=display ? metadata::fixed_slot_evidence(image,slots,witnesses,expressions.receiver_pair) : std::string{};
    std::string next;
    if (display && !image.dump && !image.is_macho() && !expressions.relative && observed_slots(out.values,witnesses)) {
        TransferTargets proof;
        PointerReturns later;
        auto later_input=[&](const auto &n,unsigned width) {return argument(image,site,n,width,proof);};
        std::array<FixedTransferSlot,metadata::Budget::slot_witnesses> slots_read{};
        if (callback_after(image,slots,site,ins,expressions.site,out.values,proof,later,later_input) &&
            collect(later,proof.values,slots_read) && observed_slots(proof.values,slots_read)) {
            next=" ; [possible] +0x"+hex_rva(later.site)+" => "+targets_text(proof.values)+
                 " if reached after +0x"+hex_rva(expressions.site)+" returns normally";
        }
    }
    if (view==CallbackView::Tables) {
        if (tables.empty()) return next;
        return std::string(expressions.optional ? " ; if reached +0x" : " ; at +0x")+
            hex_rva(expressions.site)+tables+next;
    }
    return std::string(expressions.optional ? "if reached +0x" : "+0x")+hex_rva(expressions.site)+
        " -> "+targets_text(out.values)+tables+next;
}

// A binary choice can be printed only if both destinations have consistent,
// complementary evidence. This extra walk is local to a displayed transfer.
// Stop at joins, calls and unrelated flag producers.
static std::string choice_text(const Image &image,PointerChoice choice) {
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    if (choice.test==UINT32_MAX || !intel_decoder().read(image.at(choice.test,true),ins,ops) ||
        (ins.mnemonic!=ZYDIS_MNEMONIC_CMP && ins.mnemonic!=ZYDIS_MNEMONIC_TEST) ||
        ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || !ops[0].size || ops[0].size>64) return {};
    static constexpr ZydisMnemonic branches[]{
        ZYDIS_MNEMONIC_JO,ZYDIS_MNEMONIC_JNO,ZYDIS_MNEMONIC_JB,ZYDIS_MNEMONIC_JNB,
        ZYDIS_MNEMONIC_JZ,ZYDIS_MNEMONIC_JNZ,ZYDIS_MNEMONIC_JBE,ZYDIS_MNEMONIC_JNBE,
        ZYDIS_MNEMONIC_JS,ZYDIS_MNEMONIC_JNS,ZYDIS_MNEMONIC_JP,ZYDIS_MNEMONIC_JNP,
        ZYDIS_MNEMONIC_JL,ZYDIS_MNEMONIC_JNL,ZYDIS_MNEMONIC_JLE,ZYDIS_MNEMONIC_JNLE};
    std::string rhs;
    std::optional<std::uint64_t> literal;
    if (ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER) rhs=ZydisRegisterGetString(ops[1].reg.value);
    else if (ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
        literal=ops[1].imm.value.u&value_mask(ops[0].size);
        rhs=*literal<10 ? std::to_string(*literal) : "0x"+hex_rva(*literal);
    } else return {};
    auto expr=comparison_condition(ins.mnemonic,branches[choice.condition&15],ops[0].size,
                                   ZydisRegisterGetString(ops[0].reg.value),rhs,literal);
    return expr ? *expr+" @+0x"+hex_rva(choice.test) : "";
}

void TransferDecode::next_site() {
    if (!index) return;
    if (!reuse && index->count>=128) reuse=std::make_unique<Reuse>();
    // A full index would make later sites decode every new address into
    // scratch. Retain the backing storage and start a fresh set of tags.
    if (index->count<capacity) return;
    index->tags.fill(0);
    index->count=0;
}

const TransferDecode::Data *TransferDecode::read(std::uint32_t ip,std::span<const std::uint8_t> bytes,Data &scratch) {
    // Straight-line proofs rarely revisit a node. Allocate only on a
    // longer walk, in small stable pages. No eviction can invalidate an
    // operand while a nested proof is still using it.
    if (cold) {
        --cold;
    } else {
        if (!index) index=std::make_unique<Index>();
        auto &cache=*index;
        const auto bucket=ip^(ip>>13);
        // Adjacent addresses in distinct cold sections can hash to the
        // same slot. Never replace an existing (and possibly live) record.
        for (unsigned probe=0;probe<4;++probe) {
            auto &tag=cache.tags[(bucket+probe)&(cache.tags.size()-1)];
            if (!tag) {
                if (cache.count==capacity) break;
                const auto n=cache.count;
                auto &page=cache.pages[n/block];
                if (!page) page=std::make_unique_for_overwrite<Data[]>(block);
                auto &rec=page[n%block];
                if (!once(bytes,rec)) return nullptr;
                rec.ip=ip;
                rec.written.ready=false;
                tag=static_cast<std::uint16_t>(++cache.count);
                return &rec;
            }
            const auto n=tag-1u;
            const auto &hit=cache.pages[n/block][n%block];
            if (hit.ip==ip) return &hit;
        }
    }
    return once(bytes,scratch);
}

TransferTargets TransferPaths::resolve(const Image &image,FilePointers &slots,std::uint32_t site,PointerSource input,
                                       std::string *origin,std::uint32_t entry,DispatchInput *dispatch,
                                       const ReturnedPointer *expression,bool group_offsets,std::span<FixedTransferSlot> fixed,
                                       bool extended_stack,bool observe_getter) const {
    const auto original=input;
    const bool frame_address=capture_record && !input.stack;
    constexpr unsigned budget=TransferBudget::pointer_states;
    TransferTargets out;
    AddressPath initial;
    if (expression && !initial.prepend(*expression)) {
        out.complete=false;
        return out;
    }
    // Bounds on one path to a register jump do not bind the selector
    // on its other paths. Keep these provisional rows separate from
    // independently paired base/index facts until all definitions agree.
    decltype(out.selected) ranges;
    auto table=[&](std::uint32_t ip,const ZydisDecodedOperand &memory) {
        const bool complete=out.complete;
        if (pointer_table(image,slots,ip,memory,out,origin ? &ranges : nullptr)) return true;
        // A plain [reg+disp] can also be a single field. A failed table
        // hypothesis must not poison the independent path proof below.
        out.complete=complete;
        return false;
    };
    if (input.table) {
        out.depends_on(site);
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!intel_decoder().read(image.at(site,true),ins,ops) || !indexed_pointer(ins,ops[0])) {
            out.complete=false;
            return out;
        }
        const auto &mem=ops[0].mem;
        if (table(site,ops[0])) {
            if (out.values.empty()) out.complete=false;
            else if (out.complete && !ranges.empty()) out.selected=std::move(ranges);
            return out;
        }
        if (ins.mnemonic==ZYDIS_MNEMONIC_JMP && mem.scale==8 && out.values.empty() &&
            out.imports.empty() && threaded_table(image,slots,site,ops[0],out,dispatch)) return out;
        if (mem.index!=ZYDIS_REGISTER_NONE || !initial.load(mem.disp.value)) {
            out.complete=false;
            return out;
        }
        input={gpr(mem.base)};
    }
    // Only the whole-image pass can ignore purely symbolic offsets.
    // A user-visible path or a concrete evaluation needs exact offsets.
    // Grouping can switch off mid-walk. Keep the hash chosen at entry
    // so a later exact query still finds all earlier alternatives.
    const bool hash_delta=!group_offsets || origin || dispatch || expression || capture_record;
    bool exact_offsets=hash_delta,grouped=false;
    ProofQueue<State,budget,128,512> queue(budget,decoded && decoded->reuse);
    const auto &size=queue.size;
    auto enqueue=[&](std::uint32_t ip,PointerSource source,std::uint32_t flags,const AddressPath &path) {
        auto key=ip^(ip>>10)^(static_cast<unsigned>(source.reg)*0x9e37u)^
                 (static_cast<unsigned>(source.offset)>>3)^(path.depth<<4);
        if (hash_delta) key^=(static_cast<unsigned>(path.delta)>>2)*0x45d9u;
        const auto same=[&](const State &s,std::uint32_t mask) {
            if (s.source!=source) return false;
            if (s.path.delta==path.delta) return s.path.same_loads(path);
            // An unknown array may share a symbolic base, never a slot value.
            if (exact_offsets || size<64 || !path.depth || source.stack || source.reg<0 ||
                (mask&~s.flags) || !s.path.same_loads(path)) return false;
            grouped=true;
            return true;
        };
        if (!queue.offer(ip,flags,key,same,[&](auto rest,auto head) {
            return State{ip,rest,source,path,head};
        })) out.complete=false;
    };
    enqueue(site,input,UINT32_MAX,initial);
    std::string alternate;
    bool ambiguous=false,plain_first=false,plain_second=false;
    // A direct path and a path across a call can describe the same
    // value. Spend a single display slot on it, retaining the ABI caveat.
    const auto unqualified=[](std::string_view value) {
        constexpr std::string_view tag=" (ABI)";
        return value.ends_with(tag) ? value.substr(0,value.size()-tag.size()) : value;
    };
    std::uint32_t constructor=0;
    std::int64_t member=0;
    enum class Base { Address, Input, Result, Snapshot };
    auto describe=[&](const AddressPath &path,std::string base,DispatchInput info={},Base kind=Base::Address) {
        if (!origin) return;
        const bool object=kind==Base::Input || kind==Base::Result;
        const bool plain=kind==Base::Snapshot || (kind==Base::Input && path.empty());
        if (ambiguous && !path.abi && (plain || (!plain_first && !plain_second))) return;
        info.nested=path.depth>=3 && !info.global && !info.relative;
        // A descriptor can contain a method directly, or point to an
        // operation table. Keep the two layouts distinct even at slot zero.
        if (object && (path.depth==2 || path.depth==3) && !path.after[0] &&
            !image.symbols && image.xref_dirs.exports.present) {
            const auto field=[](std::int64_t n) {return n>0 && n<=4096 && !(n&7);};
            if (field(path.delta) && (path.depth==2 || field(path.after[2])) &&
                (!path.after[1] || field(path.after[1])))
                info.descriptor={static_cast<std::uint16_t>(path.delta),
                                 static_cast<std::uint16_t>(path.depth==2 ? 0 : path.after[2]),
                                 static_cast<std::uint16_t>(path.after[1])};
        }
        auto expression=path.describe(std::move(base));
        info.spill=path.spill;
        if (dispatch && !origin->empty()) dispatch->spill|=path.spill;
        if (origin->empty()) {
            *origin=std::move(expression);
            plain_first=plain;
            if (dispatch) *dispatch=info;
        } else if (unqualified(*origin)==unqualified(expression)) {
            if (origin->size()<expression.size()) *origin=std::move(expression);
        } else if (alternate.empty()) {
            alternate=std::move(expression);
            plain_second=plain;
        } else if (unqualified(alternate)==unqualified(expression)) {
            if (alternate.size()<expression.size()) alternate=std::move(expression);
        } else {
            // Prefer a traced load or offset to a bare register or an
            // intermediate snapshot. Neither alternative becomes a proof.
            ambiguous=true;
            if (!plain && (plain_first || plain_second)) {
                if (!plain_second) {
                    *origin=std::move(alternate);
                    plain_first=false;
                }
                alternate=std::move(expression);
                plain_second=false;
            }
        }
    };
    auto global=[&](const AddressPath &path,std::uint32_t slot,std::uint32_t load=0) {
        DispatchInput info;
        if (path.empty()) info.global=slot;
        else if (path.depth==1 && !path.after[0] && path.delta>=0 && path.delta<=(1<<20)) {
            info.instance=slot;
            info.slot=path.delta;
        }
        if (load && path.depth && !path.after[0]) {
            auto &init=info.initial;
            init.root=slot;
            init.load=load;
            init.count=path.depth;
            init.offsets[0]=path.delta;
            for (unsigned i=1;i<path.depth;++i) init.offsets[i]=path.after[path.depth-i];
        }
        describe(path,"[image+0x"+hex_rva(slot)+"]",info);
    };
    const bool explain=entry!=UINT32_MAX;
    auto predicate=[&](std::uint32_t at,std::optional<unsigned> cc={}) -> PointerChoice {
        TransferTargets trace;
        for (unsigned n=0;n<12;++n) {
            ZydisDecodedInstruction ins;
            bool taken;
            if (!incoming(image,at,taken,ins,nullptr,trace) || !trace.complete ||
                ins.meta.category==ZYDIS_CATEGORY_CALL || ins.meta.category==ZYDIS_CATEGORY_INTERRUPT ||
                ins.meta.category==ZYDIS_CATEGORY_SYSCALL) return {};
            if (flag_branch(ins)) {
                if (cc) return {};
                cc=(ins.opcode&15)^unsigned(!taken);
            } else if (cc) {
                if (ins.mnemonic==ZYDIS_MNEMONIC_TEST || ins.mnemonic==ZYDIS_MNEMONIC_CMP)
                    return {at,*cc};
                if (ins.cpu_flags && (ins.cpu_flags->modified|ins.cpu_flags->set_0|ins.cpu_flags->set_1|ins.cpu_flags->undefined))
                    return {};
            }
        }
        return {};
    };
    struct Evidence { std::uint32_t target,before; PointerChoice choice; };
    std::array<Evidence,8> evidence;
    unsigned observations=0;
    auto imported=[&](std::uint32_t slot,const AddressPath &path,std::uint32_t ip,std::uint32_t flags) {
        if (expression || path.abi || path.spill || !ordinary_import_slot(image,slot)) return false;
        if (flags!=UINT32_MAX && !(flags&flag_states(image,ip,flags,out))) return true;
        exact_offsets=true;
        if (std::find(out.imports.begin(),out.imports.end(),slot)==out.imports.end()) out.imports.push_back(slot);
        return true;
    };
    auto record=[&](std::optional<std::uint32_t> target,bool low,const AddressPath &path,
                    std::uint32_t before,std::uint32_t flags) {
        if (!target || (low && image.pe.image_base>UINT32_MAX-*target)) {
            out.complete=false;
            return;
        }
        if (path.abi) {
            // A calling-convention assumption is useful context, never an
            // executable edge. The global index does not take this route.
            describe(path,"image+0x"+hex_rva(*target));
            out.complete=false;
            return;
        }
        exact_offsets=true;
        auto address=std::int64_t(*target)+path.delta;
        std::uint32_t base=*target,slot=0;
        for (auto i=path.depth;i;--i) {
            if (address<0 || address>=image.pe.image_size) {out.complete=false;return;}
            auto next=slots.mapped(static_cast<std::uint32_t>(address));
            if (!next) {
                if (i==1 && !low && !path.after[0] &&
                    imported(static_cast<std::uint32_t>(address),path,before,flags)) return;
                if (!path.store_barrier && slots.writable(static_cast<std::uint32_t>(address))) {
                    auto remaining=path;
                    remaining.depth=i-1;
                    remaining.delta=path.after[i-1];
                    remaining.store_barrier=true;
                    enqueue(before,PointerSource::global(static_cast<std::uint32_t>(address)),flags,remaining);
                    return;
                }
                if (origin) {
                    auto remaining=path;
                    remaining.depth=i;
                    remaining.delta=0;
                    if (i<=2 && !path.after[0]) {
                        remaining.depth=i-1;
                        remaining.delta=path.after[i-1];
                        global(remaining,static_cast<std::uint32_t>(address));
                    } else describe(remaining,"image+0x"+hex_rva(address));
                }
                out.complete=false;
                return;
            }
            slot=static_cast<std::uint32_t>(address);
            if (i>1) base=*next;
            address=std::int64_t(*next)+path.after[i-1];
        }
        if (address<0 || address>=image.pe.image_size || image.at(static_cast<std::uint32_t>(address),true).empty()) {
            out.complete=false;
            return;
        }
        const auto dest=static_cast<std::uint32_t>(address);
        if (!fixed.empty() && slot && !path.after[0] && !path.spill && !low) {
            const FixedTransferSlot witness{base,slot,dest};
            const auto row=std::ranges::find_if(fixed,[&](const auto &item){return !item.base || item==witness;});
            if (row!=fixed.end()) *row=witness;
            else if (const auto last=std::ranges::max_element(fixed);witness<*last) *last=witness;
        }
        if (explain && observations<=evidence.size()) {
            if (observations<evidence.size()) evidence[observations]={dest,before,path.choice};
            ++observations;
        }
        if (std::find(out.values.begin(),out.values.end(),dest)==out.values.end()) out.values.push_back(dest);
    };
    auto forward=[&](const ReturnedPointer &value,std::uint32_t before,std::uint32_t flags,AddressPath path) {
        if (!path.prepend(value)) {out.complete=false;return;}
        using Base=ReturnedPointer::Base;
        if (value.base==Base::Literal) {
            if (flags==UINT32_MAX || (flags&flag_states(image,before,flags,out)))
                record(image.from_va(value.literal),false,path,before,flags);
        } else if (value.base==Base::Input) enqueue(before,{static_cast<int>(value.reg)},flags,path);
        else if (value.base==Base::Argument)
            enqueue(before,{4,true,false,static_cast<std::int64_t>(value.literal)},flags,path);
        else out.complete=false;
    };
    unsigned suffix=budget,global_queries=0,object_queries=0,guards=32;
    unsigned frame_alias_work=TransferBudget::frame_alias_instructions;
    unsigned getter_alias_work=TransferBudget::frame_alias_instructions;
    unsigned getter_effect_work=CallbackWriteBudget::member_instructions;
    unsigned slot_leaf_calls=0;
    AbiBudget slot_leaf_work{TransferBudget::saved_slot_leaf_calls*DirectLeafCache::max_work};
    bool used_stack_proof=false,saw_getter=false;
    auto frame_displacement=[&](std::uint32_t ip,int tracked,const ZydisDecodedInstruction &ins,
                                const ZydisDecodedOperand &write)->std::optional<std::int64_t> {
        if (ins.address_width!=64 || write.mem.index!=ZYDIS_REGISTER_NONE || write.mem.segment==ZYDIS_REGISTER_FS ||
            write.mem.segment==ZYDIS_REGISTER_GS || !write.size || (write.size&7) ||
            write.mem.type!=ZYDIS_MEMOP_TYPE_MEM || ins.meta.category==ZYDIS_CATEGORY_POP ||
            ins.meta.category==ZYDIS_CATEGORY_PUSH) return {};
        const auto base=gpr(write.mem.base);
        if (base<0) return {};
        if (base==tracked) return write.mem.disp.value;
        if (!frame_alias_work) return {};
        constexpr int stack_pointer=4,frame_pointer=5;
        const auto anchors=base==frame_pointer || tracked==frame_pointer ?
            std::array{frame_pointer,stack_pointer} : std::array{stack_pointer,frame_pointer};
        for (const auto anchor:anchors) {
            if (!frame_alias_work) break;
            TransferTargets trace;
            const auto offsets=stack_inputs(image,ip,trace,&frame_alias_work,nullptr,anchor);
            out.first_page=std::min(out.first_page,trace.first_page);
            out.last_page=std::max(out.last_page,trace.last_page);
            // An incomplete scan can still safely relate registers defined
            // within the scanned suffix. Unknown offsets prove no alias fact.
            if (offsets[base]!=INT64_MIN && offsets[tracked]!=INT64_MIN)
                return offsets[base]-offsets[tracked]+write.mem.disp.value;
        }
        return {};
    };
    auto getter_call_barrier=[&](std::uint32_t ip,const ZydisDecodedInstruction &ins,const PointerSource &wanted,
                                 const AddressPath &path) {
        if (!ins.raw.imm[0].is_relative || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_width!=64 ||
            wanted.stack || wanted.reg<=0 || wanted.reg>=16 || !image.readonly_section(ip,ins.length,true) ||
            !image.loader_unchanged(ip,ins.length)) return true;
        const auto callee=std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s;
        const auto &abi=image.sysv_abi() ? sysv64_abi : win64_abi;
        if (callee<=0 || callee>=image.pe.image_size || image.at(static_cast<std::uint32_t>(callee),true).empty() ||
            abi_at(image,static_cast<std::uint32_t>(callee)).id!=abi.id || !(abi.preserved_gpr()&(1u<<wanted.reg))) return true;
        if (path.depth!=2) return false;
        if (!getter_effect_work || !getter_alias_work) return true;
        TransferTargets trace;
        auto aliases=stack_inputs(image,ip,trace,&getter_alias_work,nullptr,static_cast<unsigned>(wanted.reg));
        auto base=aliases[wanted.reg];
        if (base!=INT64_MIN) {
            for (auto &offset:aliases) if (offset!=INT64_MIN) offset-=base+path.delta;
        } else aliases.fill(INT64_MIN);
        aliases[wanted.reg]=-path.delta;
        const auto saved=ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,static_cast<ZyanU8>(wanted.reg));
        if (same_receiver(image,ip,saved,trace)) aliases[abi.gprs.front()]=-path.delta;
        return observed_member_write(image,slots,ip,aliases,getter_effect_work) || !getter_effect_work;
    };
    bool unique=true;
    unsigned next_proof=0;
    while (const auto *point=queue.next()) {
        const auto cursor=queue.cursor-1;
        const auto &[at,required,wanted,current,link]=*point;
        // The ABI qualifier persists through every load and copy.
        // Such a path can explain an origin, never prove an address
        // or import. Drain all other paths in their original order,
        // without giving them extra fuel by pruning earlier states.
        // The independent comparison proof below still runs.
        if (edges_only && current.abi && !out.complete && cursor>=next_proof) {
            next_proof=cursor+1;
            while (next_proof<size && queue[next_proof].path.abi) ++next_proof;
            if (next_proof==size) break;
        }
        if (wanted.reg<0) {
            const auto slot=static_cast<std::uint32_t>(wanted.offset);
            std::vector<StoreDefinition> definitions;
            const bool worth_initial=dispatch && unique && cursor+1==size && out.complete && current.depth &&
                !current.abi && !current.spill && !current.initial_blocked;
            bool blocked=false;
            const bool writable=++global_queries<=16 && slots.writable(slot);
            if (!writable || !stores(image,slots,slot,at,required,out,definitions,worth_initial ? &blocked : nullptr)) {
                out.complete=false;
                if (origin) {
                    std::uint32_t load=0;
                    if (writable && worth_initial && !blocked) {
                        ZydisDecodedInstruction ins;
                        ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
                        if (intel_decoder().read(image.at(at,true),ins,args) && ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
                            ins.operand_count_visible==2 && args[1].type==ZYDIS_OPERAND_TYPE_MEMORY && args[1].size==64 &&
                            args[1].mem.base==ZYDIS_REGISTER_RIP && static_address(image,at,ins,args[1])==slot &&
                            image.readonly_section(at,ins.length,true) && image.loader_unchanged(at,ins.length)) load=at;
                    }
                    global(current,slot,load);
                }
                continue;
            }
            unique &= definitions.size()==1;
            auto next=current;
            next.store_barrier=true;
            for (const auto &d:definitions) {
                auto path=next;
                if (explain && definitions.size()>1 && d.value.choice.test==UINT32_MAX &&
                    path.choice.test==UINT32_MAX) path.choice=predicate(d.ip);
                forward(d.value,d.ip,d.flags,path);
            }
            continue;
        }
        // A saved input alone cannot identify a destination. Always
        // retain the site-specific comparison check below. For a nested
        // field, only shortcut a path already conditional on the ABI
        // after the last possible store and constructor have been handled.
        if (!wanted.stack && !wanted.low && wanted.reg<16) {
            const auto &copy=saved_inputs[wanted.reg];
            if (copy.reg>=0 && at>=copy.from &&
                (current.empty() || (current.abi && current.store_barrier && current.depth>=3))) {
                unique=false;
                out.complete=false;
                if (origin) {
                    auto p=current;
                    p.abi=true;
                    const auto src=ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,static_cast<ZyanU8>(copy.reg));
                    describe(p,"entry."+std::string(ZydisRegisterGetString(src)),{},Base::Input);
                }
                continue;
            }
        }
        // If earlier paths disagree, keep the last shared field expression
        // at its actual read site. A register at a join is not an argument.
        if (origin && unique && !wanted.low && !wanted.stack && wanted.reg<16 && current.depth &&
            (suffix==budget || current.depth>queue[suffix].path.depth)) suffix=cursor;
        out.depends_on(at);
        TransferDecode::Straight *straight=nullptr;
        if (decoded && decoded->reuse && !frame_address && !wanted.stack && wanted.reg<16 && required==UINT32_MAX) {
            auto &steps=decoded->reuse->steps;
            straight=&steps[(at^(at>>12))&(steps.size()-1)];
            if (straight->ip==at && (straight->unchanged&(1u<<wanted.reg)) &&
                (!current.depth || current.store_barrier || !straight->store)) {
                auto path=current;
                if (dispatch && path.depth) path.initial_blocked|=straight->initial_blocked;
                if (observe_getter && path.depth) path.getter_blocked|=straight->initial_blocked;
                enqueue(at-straight->length,wanted,required,path);
                unique &= size<=cursor+2;
                continue;
            }
        }
        const bool starts=root(at);
        if (starts) {
            unique=false;
            out.complete=false;
            if (origin && at==entry && !wanted.low && wanted.reg>=0 && wanted.reg<16) {
                const auto reg=ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,static_cast<ZyanU8>(wanted.reg));
                auto expression=current;
                if (!wanted.stack || expression.load(wanted.offset)) {
                    DispatchInput info;
                    if (expression.depth==2 && !expression.after[0] && !wanted.stack)
                        info={wanted.reg,expression.delta,expression.after[1]};
                    describe(expression,"entry."+std::string(ZydisRegisterGetString(reg)),info,
                             wanted.stack ? Base::Address : Base::Input);
                }
            }
        }
        const auto fast=[&](std::uint32_t ip,std::span<const std::uint8_t> bytes) {
            if (frame_address || wanted.stack || at-ip>bytes.size()) return false;
            auto src=wanted;
            auto transparent=[&](std::span<const std::uint8_t> code) {
                if (required!=UINT32_MAX) return code.size()==1 && code.front()==0x90;
                const auto quick=register_step(code);
                if (quick.length!=code.size() || (dispatch && current.depth && !current.initial_blocked && quick.destination==4))
                    return false;
                if (quick.destination==src.reg) {
                    if (quick.copy_from<0) return false;
                    src.reg=quick.copy_from;
                }
                return true;
            };
            if (!transparent(bytes.first(at-ip))) return false;
            // After a fork, count straight-line runs as one step to
            // leave room for every arm. Hash collisions must never
            // decide which source gets visited first. Stop at joins,
            // flag dependencies, entries or unclassified operations.
            if (!unique) for (unsigned n=1;n<32;++n) {
                const auto len=previous(ip);
                if (!len || len>ip || root(ip)) break;
                bool branch=false;
                if (!predecessors(ip,[&](auto){branch=true;}) || branch) break;
                const auto data=image.at(ip-len,true);
                if (data.size()<len || !transparent(data.first(len))) break;
                ip-=len;
            }
            enqueue(ip,src,required,current);
            return true;
        };
        auto step=[&](ProofEdge edge) {
            const auto ip=edge.ip;
            auto flags=edge.flags;
            const bool fallthrough=edge.fallthrough,sole=edge.sole;
            const auto &ins=edge.at.ins;
            const auto &ops=edge.at.ops;
            const auto m=ins.mnemonic;
            const auto cat=ins.meta.category;
            if (frame_address && cat!=ZYDIS_CATEGORY_CALL) {
                // A stack-relative address is useful only in the same
                // frame. Do not carry it across pushes, pops or realignment.
                for (unsigned i=0;i<ins.operand_count;++i)
                    if (ops[i].type==ZYDIS_OPERAND_TYPE_REGISTER && gpr(ops[i].reg.value)==4 &&
                        (ops[i].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) {out.complete=false;return;}
            }
            if (wanted.reg>=16 && (cat==ZYDIS_CATEGORY_CALL || cat==ZYDIS_CATEGORY_INTERRUPT ||
                cat==ZYDIS_CATEGORY_SYSCALL || cat==ZYDIS_CATEGORY_SYSTEM || cat==ZYDIS_CATEGORY_SYSRET ||
                cat==ZYDIS_CATEGORY_RET || resets_callback_lanes(m))) {out.complete=false;return;}
            // A prior write can define the field itself, even for an
            // otherwise unknown object. Only forward a complete matching
            // store. Any possible alias in between blocks this proof.
            auto path=current;
            if (observe_getter && path.depth && !path.getter_blocked) {
                path.getter_blocked=cat==ZYDIS_CATEGORY_CALL ? getter_call_barrier(ip,ins,wanted,path) :
                    std::ranges::any_of(std::span(ops,ins.operand_count),[&](const auto &operand) {
                        return initial_barrier(ins,ops,operand);
                    });
            }
            if (dispatch && path.depth && !path.initial_blocked) {
                path.initial_blocked=cat==ZYDIS_CATEGORY_CALL || std::ranges::any_of(
                    std::span(ops,ins.operand_count),[&](const auto &operand) {return initial_barrier(ins,ops,operand);});
            }
            if (!wanted.low && !path.abi && cat==ZYDIS_CATEGORY_CALL && ins.raw.imm[0].is_relative &&
                !image.go_code(ip) && !path.store_barrier &&
                (wanted.stack ? (wanted.reg==4 || wanted.reg==5) : path.depth!=0) && ++object_queries<=8) {
                exact_offsets=true;
                auto field=path;
                if (!wanted.stack || field.load(wanted.offset)) {
                    StoreQuery key{0,wanted.reg,field.delta};
                    std::array<std::int64_t,16> offsets;
                    if (wanted.reg==4) {
                        offsets=stack_inputs(image,ip,out);
                        key.stack=&offsets;
                    }
                    const auto saved=ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,static_cast<ZyanU8>(wanted.reg));
                    if (nonvolatile_gpr(saved,image.sysv_abi()) && same_receiver(image,ip,saved,out))
                        key.alias=image.sysv_abi() ? 7 : 1;
                    PointerReturns effect;
                    auto input_value=[&](const auto &base,unsigned width) {
                        return argument(image,ip,base,width,out);
                    };
                    if (pointer_returns(image,slots,ip,ins,out,effect,input_value,false,&key)) {
                        unique &= effect.count+unsigned(effect.optional)<=1;
                        auto remaining=field;
                        remaining.delta=remaining.after[--remaining.depth];
                        remaining.after[remaining.depth]=0;
                        remaining.store_barrier=true;
                        for (unsigned i=0;i<effect.count;++i) forward(effect.values[i],ip,flags,remaining);
                        if (effect.optional) {
                            if (path.choice.test==UINT32_MAX) path.choice=effect.passthrough;
                            enqueue(ip,wanted,flags,path);
                        }
                        return;
                    }
                }
            }
            // A symbolic return summary can reject unrelated arithmetic.
            // The shared CFG footprint can still prove the caller spill
            // intact across a direct callee with no memory writes.
            if (extended_stack && cat==ZYDIS_CATEGORY_CALL && wanted.stack && wanted.reg==4 && !path.abi &&
                ins.raw.imm[0].is_relative && ins.raw.imm[0].value.s && ins.operand_width==64 &&
                ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && !image.is_macho() && !image.go_code(ip) &&
                wanted.offset>=(image.sysv_abi() ? sysv64_abi.shadow : win64_abi.shadow) &&
                slot_leaf_calls<TransferBudget::saved_slot_leaf_calls &&
                slot_leaf_work.remaining>=DirectLeafCache::max_work) {
                ++slot_leaf_calls;
                const auto target=std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s;
                if (target>0 && target<image.pe.image_size && image.readonly_section(ip,ins.length,true) &&
                    image.loader_unchanged(ip,ins.length)) {
                    const auto callee=static_cast<std::uint32_t>(target);
                    const auto owner=image.runtime_piece(callee);
                    if ((!owner || (owner->begin==callee && owner->entry==callee && !owner->handler &&
                                    (!image.is_elf() || !elf_eh_frame(image,callee,owner->end)))) &&
                        readonly_leaf_untouched(image,callee,slot_leaf_work)) {
                        used_stack_proof=true;
                        out.depends_on(callee);
                        if (owner) out.depends_on(owner->end-1);
                        enqueue(ip,wanted,flags,path);
                        return;
                    }
                }
            }
            if (path.depth && !path.store_barrier && !wanted.stack) {
                for (unsigned i=0;i<ins.operand_count;++i) {
                    const auto &v=ops[i];
                    if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                    if (gpr(v.mem.base)==wanted.reg) exact_offsets=true;
                    const auto displacement=!wanted.low && wanted.reg<16 &&
                        (!path.abi || gpr(v.mem.base)==wanted.reg) ?
                        frame_displacement(ip,wanted.reg,ins,v) : std::nullopt;
                    if (displacement) exact_offsets=true;
                    if (displacement && (*displacement>=path.delta+8 || *displacement+v.size/8<=path.delta)) continue;
                    if (!i && displacement && !path.abi) {
                        if (auto lane=packed_store(ins,ops,path.delta-*displacement)) {
                            path.delta=path.after[--path.depth];
                            path.after[path.depth]=0;
                            path.store_barrier=true;
                            enqueue(ip,*lane,flags,path);
                            return;
                        }
                    }
                    if (!i && displacement && !path.abi && *displacement==path.delta && m==ZYDIS_MNEMONIC_MOV &&
                        indexed_pointer(ins,v) && !(v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) &&
                        ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && gpr(ops[1].reg.value)>=0) {
                        path.delta=path.after[--path.depth];
                        path.after[path.depth]=0;
                        path.store_barrier=true;
                        enqueue(ip,{gpr(ops[1].reg.value)},flags,path);
                        return;
                    }
                    path.store_barrier=true;
                    break;
                }
            }
            if (path.depth && (cat==ZYDIS_CATEGORY_CALL || (wanted.stack && wanted.reg!=4))) path.store_barrier=true;
            auto push=[&](std::uint32_t where,PointerSource key){enqueue(where,key,flags,path);};
            auto accept=[&](std::optional<std::uint32_t> value,bool low) {
                if (flags==UINT32_MAX || (flags&flag_states(image,ip,flags,out))) record(value,low,path,ip,flags);
            };
            if (dispatch && !constructor && cat==ZYDIS_CATEGORY_CALL && ins.raw.imm[0].is_relative &&
                !image.symbols && !wanted.low) {
                const auto saved=ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,static_cast<ZyanU8>(wanted.reg));
                auto object=path;
                // RBP is also a general callee-saved register in functions
                // without a frame pointer. Recover the pending object load.
                const bool loaded=!wanted.stack || (saved==ZYDIS_REGISTER_RBP && object.load(wanted.offset));
                const auto callee=std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s;
                if (loaded && object.depth==2 && !object.delta && !object.after[0] && object.after[1]>=0 &&
                    object.after[1]<32768 && !(object.after[1]&7) && callee>0 && callee<image.pe.image_size &&
                    win64_nonvolatile_gpr(saved) && same_receiver(image,ip,saved,out)) {
                    constructor=static_cast<std::uint32_t>(callee);
                    member=object.after[1];
                }
            }
            // A caller can save its receiver above the Win64 shadow
            // space while calling an import. Carry this as a condition
            // only in local views, never into confirmed edges or xrefs.
            if (origin && dispatch && !image.symbols && cat==ZYDIS_CATEGORY_CALL &&
                wanted.stack && wanted.reg==4 && !wanted.low && wanted.offset>=32 &&
                !(wanted.offset&7) && path.depth && !image.go_code(ip)) {
                const auto dest=std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s;
                if (ins.raw.imm[0].is_relative ?
                    (dest>0 && dest<image.pe.image_size && ordinary_import_thunk(image,static_cast<std::uint32_t>(dest))) :
                    ordinary_import_transfer(image,ip,ins,ops[0])) {
                    path.abi=path.spill=path.store_barrier=true;
                    out.complete=false;
                    push(ip,wanted);
                    return;
                }
            }
            // A load through RBP can be a field read. Keep the pending
            // dereference across a call only as a pointer expression, never
            // forward a pre-call write to a possibly modified stack slot.
            if (cat==ZYDIS_CATEGORY_CALL && wanted.stack && !wanted.low && wanted.reg==5 &&
                ins.raw.imm[0].is_relative && !image.go_code(ip)) {
                const bool kept=direct_call_preserves(image,ip,ins,ZYDIS_REGISTER_RBP);
                if (kept || (origin && direct_call_preserves(image,ip,ins,ZYDIS_REGISTER_RBP,true))) {
                    auto object=path;
                    if (object.load(wanted.offset)) {
                        object.abi|=!kept;
                        object.store_barrier=true;
                        enqueue(ip,{wanted.reg},flags,object);
                        return;
                    }
                }
            }
            if (capture_record && cat==ZYDIS_CATEGORY_CALL && !wanted.stack && !wanted.low &&
                wanted.reg<16 && path.empty() && !image.go_code(ip) &&
                win64_nonvolatile_gpr(ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,static_cast<ZyanU8>(wanted.reg)))) {
                path.store_barrier=true;
                push(ip,wanted);
                return;
            }
            if (cat==ZYDIS_CATEGORY_CALL && !wanted.stack && ins.raw.imm[0].is_relative) {
                const auto reg=ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,static_cast<ZyanU8>(wanted.reg));
                if ((path.abi && nonvolatile_gpr(reg,image.sysv_abi()) && !image.go_code(ip)) ||
                    direct_call_preserves(image,ip,ins,reg)) {push(ip,wanted);return;}
                if (reg==ZYDIS_REGISTER_RAX && !wanted.low) {
                    ZydisDecodedInstruction def;
                    ZydisDecodedOperand src;
                    if (auto pc=direct_pointer_getter(image,ip,ins,def,src)) {
                        out.depends_on(*pc);
                        const bool load=def.mnemonic==ZYDIS_MNEMONIC_MOV;
                        if (src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                            accept(image.from_va(src.imm.value.u),false);
                            return;
                        }
                        if (src.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr(src.reg.value)>=0 &&
                            src.reg.value!=ZYDIS_REGISTER_RSP) {
                            push(ip,{gpr(src.reg.value)});
                            return;
                        }
                        if (auto addr=static_address(image,*pc,def,src)) {
                            if (!load) accept(addr,false);
                            else {
                                const auto value=slots.mapped(*addr);
                                if (!value && path.empty() && imported(*addr,path,ip,flags)) return;
                                if (!value && slots.writable(*addr))
                                    enqueue(ip,PointerSource::global(*addr),flags,path);
                                else {
                                    if (!value && origin) global(path,*addr);
                                    accept(value,false);
                                }
                            }
                            return;
                        }
                        if (src.type==ZYDIS_OPERAND_TYPE_MEMORY && def.address_width==64 &&
                            src.mem.index==ZYDIS_REGISTER_NONE && gpr(src.mem.base)>=0 &&
                            src.mem.base!=ZYDIS_REGISTER_RSP && (!load || indexed_pointer(def,src))) {
                            auto next=path;
                            if (!load) next.delta+=src.mem.disp.value;
                            else if (!next.load(src.mem.disp.value)) {out.complete=false;return;}
                            enqueue(ip,{gpr(src.mem.base)},flags,next);
                            return;
                        }
                    }
                    // Expand the return only when the single-producer fast
                    // path failed. Compose callee reads in reverse order so
                    // that the caller still supplies every base address.
                    PointerReturns returns;
                    auto input_value=[&](const auto &n,unsigned width) {
                        return argument(image,ip,n,width,out);
                    };
                    if (pointer_returns(image,slots,ip,ins,out,returns,input_value)) {
                        if (returns.count>1) unique=false;
                        for (unsigned i=0;i<returns.count;++i) forward(returns.values[i],ip,flags,path);
                        return;
                    }
                }
            }
            if (cat==ZYDIS_CATEGORY_CALL || cat==ZYDIS_CATEGORY_INTERRUPT || cat==ZYDIS_CATEGORY_SYSCALL ||
                cat==ZYDIS_CATEGORY_SYSTEM || cat==ZYDIS_CATEGORY_SYSRET || cat==ZYDIS_CATEGORY_RET) {
                if (origin && cat==ZYDIS_CATEGORY_CALL && !wanted.low) {
                    const auto reg=ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,static_cast<ZyanU8>(wanted.reg));
                    auto next=path;
                    const auto callee=ins.raw.imm[0].is_relative ? std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s : -1;
                    const bool object=dispatch && !wanted.stack && path.depth==2 &&
                        !path.delta && !path.after[0] && path.after[1]>=0 && path.after[1]<32768 &&
                        !(path.after[1]&7) && ins.raw.imm[0].is_relative && callee>0 && callee<image.pe.image_size;
                    if (!wanted.stack && !wanted.reg) {
                        DispatchInput info;
                        if (object) {
                            saw_getter=true;
                            if (!image.symbols) {info.getter=static_cast<std::uint32_t>(callee);info.slot=path.after[1];}
                            // Only the explicit view may keep a result
                            // witness through ordinary direct calls. Its
                            // memory and ABI conditions remain visible.
                            if (observe_getter && sole && cursor+1==size && !current.spill && !current.getter_blocked &&
                                image.readonly_section(ip,ins.length,true) && image.loader_unchanged(ip,ins.length)) {
                                info.getter_call=ip;
                                info.getter_entry=static_cast<std::uint32_t>(callee);
                                info.slot=path.after[1];
                            }
                        }
                        describe(path,"result(+0x"+hex_rva(ip)+")",info,Base::Result);
                    }
                    else if (!wanted.stack && nonvolatile_gpr(reg,image.sysv_abi()) && !image.go_code(ip)) {
                        next.abi=true;
                        enqueue(ip,wanted,flags,next);
                    } else if (!wanted.stack || next.load(wanted.offset)) {
                        describe(next,std::string(ZydisRegisterGetString(reg))+"@+0x"+hex_rva(at),{},Base::Snapshot);
                    }
                }
                out.complete=false; return;
            }
            auto source=[&](const ZydisDecodedOperand &v,bool low) {
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr(v.reg.value)>=0 && v.size>=32)
                    push(ip,{gpr(v.reg.value),false,low || v.size==32});
                else if (v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
                    accept(image.from_va(low ? static_cast<std::uint32_t>(v.imm.value.u) : v.imm.value.u),false);
                else if (stack_operand(v,ins)) push(ip,{gpr(v.mem.base),true,low || v.size==32,v.mem.disp.value});
                else if (!low && indexed_pointer(ins,v)) {
                    if (!path.abi && path.empty()) {
                        const auto possible=flags==UINT32_MAX ? flags : flag_states(image,ip,flags,out);
                        if (!(possible&flags)) return;
                        if (!(possible&~flags) && table(ip,v)) return;
                        // A dynamic load is evidence, never an edge. Even
                        // after a fork it can be the unique source if all
                        // paths have converged on the final pending state.
                        if (origin && explain && sole && cursor+1==size && out.complete && !path.spill &&
                            out.values.empty() && out.imports.empty() && origin->empty() &&
                            !wanted.stack && !original.stack && !original.table && !expression &&
                            m==ZYDIS_MNEMONIC_MOV && gpr(v.mem.base)>=0 && gpr(v.mem.index)>=0 &&
                            win64_register_jump_length(image,site))
                            describe(path,indexed_load_at(ip,v),{},Base::Snapshot);
                    }
                    auto next=path;
                    if (v.mem.index==ZYDIS_REGISTER_NONE && next.load(v.mem.disp.value))
                        enqueue(ip,{gpr(v.mem.base)},flags,next);
                    else out.complete=false;
                } else if (auto slot=static_address(image,ip,ins,v); slot && v.size==64) {
                    auto value=path.empty() ? slots.get(*slot) : slots.mapped(*slot);
                    if (!value && !low && path.empty() && imported(*slot,path,ip,flags)) return;
                    if (!value && !low && slots.writable(*slot)) {
                        enqueue(ip,PointerSource::global(*slot),flags,path);
                        return;
                    }
                    if (!value && origin && !low) global(path,*slot);
                    accept(value,low);
                }
                else out.complete=false;
            };
            auto vector_source=[&](unsigned lane) {
                const auto from=callback_lane(ins,lane);
                if (!from || ops[0].size>128 || ops[0].size<64*(lane+1) ||
                    (ops[0].actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) {out.complete=false;return;}
                auto v=lane_operand(ops,*from);
                if (v.size<64*(from->lane+1) || v.size>128) {out.complete=false;return;}
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                    const auto id=vector_id(v.reg.value);
                    if (id>=0 && ZydisRegisterGetClass(v.reg.value)==ZYDIS_REGCLASS_XMM)
                        push(ip,{16+2*id+static_cast<int>(from->lane)});
                    else if (!from->lane && v.size==64 && gpr(v.reg.value)>=0) source(v,false);
                    else out.complete=false;
                } else if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && ins.address_width==64 &&
                           v.mem.index==ZYDIS_REGISTER_NONE && v.mem.segment!=ZYDIS_REGISTER_FS &&
                           v.mem.segment!=ZYDIS_REGISTER_GS && v.mem.type==ZYDIS_MEMOP_TYPE_MEM) {
                    v.size=64;
                    v.mem.disp.value+=8*from->lane;
                    source(v,false);
                } else out.complete=false;
            };
            if (wanted.reg>=16) {
                const int reg=(wanted.reg-16)/2;
                for (unsigned i=0;i<ins.operand_count;++i) {
                    const auto &v=ops[i];
                    if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) ||
                        vector_id(v.reg.value)!=reg) continue;
                    if (i) out.complete=false;
                    else vector_source(wanted.reg&1);
                    return;
                }
                push(ip,wanted);
                return;
            }
            if (wanted.stack) {
                if (wanted.reg==4 && extended_stack && !path.abi &&
                    (m==ZYDIS_MNEMONIC_PUSH || m==ZYDIS_MNEMONIC_POP || m==ZYDIS_MNEMONIC_LEA)) {
                    const auto shift=fixed_frame_shift(ins,ops);
                    if (shift && (m!=ZYDIS_MNEMONIC_POP || gpr(ops[0].reg.value)>=0)) {
                        const auto width=wanted.low ? 4 : 8;
                        if (shift->pushes && wanted.offset<8 && wanted.offset>-width) {
                            if (wanted.offset || ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || ops[0].size!=64 ||
                                gpr(ops[0].reg.value)<0 || ops[0].reg.value==ZYDIS_REGISTER_RSP) {
                                out.complete=false;
                                return;
                            }
                            if (path.depth) path.store_barrier=true;
                            used_stack_proof=true;
                            source(ops[0],wanted.low);
                            return;
                        }
                        if (wanted.offset<INT32_MIN || wanted.offset>INT32_MAX) {out.complete=false;return;}
                        auto adjusted=wanted;
                        adjusted.offset+=shift->delta;
                        used_stack_proof=true;
                        push(ip,adjusted);
                        return;
                    }
                }
                // The SS default segment does not prove that RBP holds
                // a frame address. Its defining load may itself come from
                // another object, a spill, or a read-only pointer slot.
                if (wanted.reg==5 && !wanted.low && (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_LEA) &&
                    ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[0].reg.value==ZYDIS_REGISTER_RBP) {
                    const auto &src=ops[1];
                    if ((m==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                         src.reg.value==ZYDIS_REGISTER_RSP) ||
                        (m==ZYDIS_MNEMONIC_LEA && ins.address_width==64 && src.mem.base==ZYDIS_REGISTER_RSP &&
                         src.mem.index==ZYDIS_REGISTER_NONE)) {
                        push(ip,{4,true,false,wanted.offset+(m==ZYDIS_MNEMONIC_LEA ? src.mem.disp.value : 0)});
                        return;
                    }
                    if (!path.load(wanted.offset)) {out.complete=false;return;}
                    path.store_barrier=true;
                    if (m==ZYDIS_MNEMONIC_MOV) source(src,false);
                    else if (const auto slot=static_address(image,ip,ins,src)) accept(slot,false);
                    else if (ins.address_width==64 && src.mem.index==ZYDIS_REGISTER_NONE &&
                             src.mem.base!=ZYDIS_REGISTER_RSP && gpr(src.mem.base)>=0) {
                        path.delta+=src.mem.disp.value;
                        push(ip,{gpr(src.mem.base)});
                    } else out.complete=false;
                    return;
                }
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
                    const auto displacement=frame_slot(v,ins.address_width) && gpr(v.mem.base)==wanted.reg ?
                        std::optional{v.mem.disp.value} : !path.abi ? frame_displacement(ip,wanted.reg,ins,v) : std::nullopt;
                    if (!displacement) {
                        if (static_address(image,ip,ins,v)) continue;
                        out.complete=false; return;
                    }
                    const auto offset=*displacement;
                    const auto width=wanted.low ? 4 : 8;
                    if (offset>=wanted.offset+width || offset+v.size/8<=wanted.offset) continue;
                    if (!i && offset==wanted.offset && m==ZYDIS_MNEMONIC_MOV && v.size>=width*8) {
                        if (path.depth) path.store_barrier=true;
                        source(ops[1],wanted.low);
                    } else if (!i && !wanted.low) {
                        if (auto lane=packed_store(ins,ops,wanted.offset-offset)) {
                            if (path.depth) path.store_barrier=true;
                            push(ip,*lane);
                        } else out.complete=false;
                    } else out.complete=false;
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
                    unique=false;
                    auto old=wanted; old.low=low;
                    const auto yes=condition_set(ins.opcode);
                    flags&=flag_states(image,ip,yes,out);
                    if (flags&~yes) {
                        auto unchanged=path;
                        if (explain && (flags&yes) && path.choice.test==UINT32_MAX) {
                            path.choice=predicate(ip,ins.opcode&15);
                            unchanged.choice=path.choice;
                            if (unchanged.choice.test!=UINT32_MAX) unchanged.choice.condition^=1;
                        }
                        enqueue(ip,old,flags&~yes,unchanged);
                    }
                    flags&=yes;
                    if (flags) source(ops[1],low);
                } else if (!low && (m==ZYDIS_MNEMONIC_MOVQ || m==ZYDIS_MNEMONIC_VMOVQ)) vector_source(0);
                else if (m==ZYDIS_MNEMONIC_MOV) source(ops[1],low);
                else if (!low && (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) &&
                         ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                    auto next=path;
                    const auto amount=ops[1].imm.value.s;
                    next.delta+=m==ZYDIS_MNEMONIC_ADD ? amount : -amount;
                    enqueue(ip,wanted,flags,next);
                } else if (!low && m==ZYDIS_MNEMONIC_LEA && ins.address_width==64 &&
                           ops[1].mem.index==ZYDIS_REGISTER_NONE && gpr(ops[1].mem.base)>=0) {
                    auto next=path;
                    next.delta+=ops[1].mem.disp.value;
                    if (frame_address && !next.depth && ops[1].mem.base==ZYDIS_REGISTER_RSP) {
                        if (out.stack_base && *out.stack_base!=next.delta) out.complete=false;
                        else out.stack_base=next.delta;
                        return;
                    }
                    if (next.depth && ops[1].mem.base==ZYDIS_REGISTER_RSP && !next.store_barrier) {
                        exact_offsets=true;
                        const auto slot=next.delta;
                        next.delta=next.after[--next.depth];
                        next.after[next.depth]=0;
                        enqueue(ip,{4,true,false,slot},flags,next);
                    } else enqueue(ip,{gpr(ops[1].mem.base)},flags,next);
                } else if (!low && m==ZYDIS_MNEMONIC_ADD && ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                           ops[1].size==64 && ops[1].reg.value!=v.reg.value) {
                    // A CMOVNZ keeps this 64-bit sum only if it is zero.
                    // Test the flags required after ADD, before its own
                    // writes are forgotten for earlier instructions.
                    if (!(required&~zf) && path.empty() && !image.from_va(0)) {
                        out.complete=false;
                        return;
                    }
                    // Recover the address calculation even when a bound
                    // cannot be proved. Never enumerate adjacent offsets.
                    auto before=ip;
                    bool taken;
                    ZydisDecodedInstruction load;
                    ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
                    const auto a=v.reg.value,b=ops[1].reg.value;
                    if (incoming(image,before,taken,load,args,out) && !taken && load.address_width==64 &&
                        (load.mnemonic==ZYDIS_MNEMONIC_MOVSXD || load.mnemonic==ZYDIS_MNEMONIC_MOV) &&
                        args[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                        args[1].type==ZYDIS_OPERAND_TYPE_MEMORY && args[1].size==32 &&
                        args[1].mem.segment!=ZYDIS_REGISTER_FS && args[1].mem.segment!=ZYDIS_REGISTER_GS &&
                        ((gpr(args[0].reg.value)==gpr(a) && args[1].mem.base==b) ||
                         (gpr(args[0].reg.value)==gpr(b) && args[1].mem.base==a)) && gpr(args[1].mem.index)>=0) {
                        const auto &mem=args[1].mem;
                        const bool rva=load.mnemonic==ZYDIS_MNEMONIC_MOV;
                        const auto jump_length=rva ? win64_register_jump_length(image,site) : 0u;
                        if (args[0].size!=(rva ? 32 : 64) ||
                            (rva && (!jump_length || mem.scale!=4 || mem.disp.value<=0 || mem.index==mem.base ||
                                     !path.empty() || path.abi || path.spill))) {out.complete=false;return;}
                        const bool relative=!rva && !mem.disp.value && mem.scale==4 && mem.index!=mem.base &&
                                            path.empty() && !path.abi;
                        const auto inputs=table_inputs(image,before,mem.base,mem.index,out,origin!=nullptr);
                        if (rva && out.complete && inputs.closed && inputs.base_known && !inputs.distinct &&
                            !inputs.guarded_indices && !inputs.abi_indices && inputs.pairs.size()==1 &&
                            inputs.base==image.pe.image_base && ip+ins.length==site) {
                            const auto row=inputs.pairs.front().second;
                            if (const auto dest=fixed_rva_target(image,before,site,jump_length,args[1],row)) {
                                accept(*dest,false);
                                if (origin) out.selected.emplace_back(static_cast<std::uint32_t>(row),*dest);
                                return;
                            }
                        }
                        if (relative && (!inputs.pairs.empty() || (inputs.closed && inputs.guarded_indices))) {
                            bool exact=inputs.closed;
                            if (exact && inputs.guarded_indices) {
                                // Adjacent data can also look like a signed
                                // displacement. Check only the rows each
                                // path admitted for its own base, and
                                // validate all of them before publication.
                                const auto range=image.function_range(site);
                                exact=range && inputs.base_known && out.complete &&
                                    checked_rows(inputs.ranges,[&](std::uint64_t va,unsigned row) {
                                        const auto table=image.from_va(va);
                                        return table ? conditional_target(image,slots,*range,*table,{},row) : std::nullopt;
                                    },[&](unsigned row,std::uint32_t dest) {
                                        accept(dest,false);
                                        if (origin) out.selected.emplace_back(row,dest);
                                    });
                            }
                            for (auto [va,value]:inputs.pairs) {
                                const auto address=image.from_va(va);
                                if (!address || value>(UINT32_MAX-*address)/4) {exact=false;continue;}
                                const auto offset=4*static_cast<std::uint32_t>(value);
                                const auto slot=*address+offset;
                                if (!image.readonly_section(*address,std::size_t(offset)+4) || !slots.fixed_word(slot,4)) {
                                    exact=false;
                                    continue;
                                }
                                const auto target=std::int64_t(*address)+load_word<std::int32_t>(image.at(slot).data());
                                ZydisDecodedInstruction first;
                                if (target<0 || target>=image.pe.image_size ||
                                    !intel_decoder().read(image.at(static_cast<std::uint32_t>(target),true),first,nullptr)) {
                                    exact=false;
                                    continue;
                                }
                                const auto dest=static_cast<std::uint32_t>(target);
                                accept(dest,false);
                                if (origin && std::find(out.values.begin(),out.values.end(),dest)!=out.values.end())
                                    out.selected.emplace_back(static_cast<std::uint32_t>(value),dest);
                            }
                            if (exact) return;
                        }
                        if (!origin) {out.complete=false;return;}
                        const std::string base=ZydisRegisterGetString(mem.base);
                        auto expr=base+(rva ? "+u32" : "+i32")+indexed_load_at(before,args[1]);
                        DispatchInput info;
                        const auto address=inputs.base && !inputs.distinct ? image.from_va(*inputs.base) : std::nullopt;
                        if (address) {
                            expr+=std::string(inputs.base_known ? " (" : " (if ")+base+"=+0x"+hex_rva(*address)+")";
                            if (relative) {
                                info.relative=*address;
                                info.load=before;
                                info.conditional_base=!inputs.base_known;
                                if (inputs.base_known) info.guarded_indices=inputs.guarded_indices;
                                info.abi_indices=inputs.abi_indices;
                                // Only the contiguous load/add/jump form with
                                // the original base untouched can seed an arm.
                                info.loop_base=args[0].reg.value==a && ip+ins.length==site &&
                                               !input.stack && !input.table && input.reg==gpr(a);
                                info.index=gpr(mem.index);
                                // Only the caller's ABI projection can use
                                // this proof. Require a single producer of the
                                // jump target and every literal row accounted
                                // for. A new destination would add predecessors
                                // and require a fresh closure, so reject it.
                                if (inputs.abi_covered && info.loop_base && sole && at==site && fallthrough &&
                                    out.complete && !path.spill && out.imports.empty() &&
                                    out.selected.size()==inputs.pairs.size() && !image.sysv_abi()) {
                                    if (const auto range=image.function_range(site)) {
                                        bool repeats=true;
                                        for (auto rows=inputs.abi_indices;rows;rows&=rows-1) {
                                            const auto dest=conditional_target(image,slots,*range,*address,{},std::countr_zero(rows));
                                            if (!dest || std::find(out.values.begin(),out.values.end(),*dest)==out.values.end()) {
                                                repeats=false;
                                                break;
                                            }
                                        }
                                        info.same_local_targets=repeats;
                                    }
                                }
                            }
                        }
                        describe(path,std::move(expr),info);
                    }
                    out.complete=false;
                } else if (m==ZYDIS_MNEMONIC_LEA) accept(static_address(image,ip,ins,ops[1]),low);
                else out.complete=false;
                return;
            }
            // All explicit and implicit GPR writes have been checked.
            // A pending load must still test any possible intervening store.
            if (sole && straight && !starts && !flag_branch(ins)) {
                if (straight->ip!=at) {
                    *straight={at,0,ins.length,false,false};
                    for (unsigned j=0;j<ins.operand_count;++j) {
                        if (ops[j].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                            (ops[j].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) straight->store=true;
                        straight->initial_blocked|=initial_barrier(ins,ops,ops[j]);
                    }
                }
                straight->unchanged|=1u<<wanted.reg;
            }
            push(ip,wanted);
        };
        proof_inputs(image,*point,out,&guards,step,[&]{out.complete=false;},fast,&unique);
        unique &= size<=cursor+2;
    }
    // A different incoming path may have exposed a base, a matching
    // store or a frame conversion after we grouped a loop. Discard the
    // speculative walk and replay in original order with the full budget.
    if (grouped) {
        if (exact_offsets || !out.values.empty()) {
            std::ranges::fill(fixed,FixedTransferSlot{});
            return resolve(image,slots,site,original,origin,entry,dispatch,expression,false,fixed,extended_stack,observe_getter);
        }
        out.complete=false;
    }
    if (dispatch && !alternate.empty()) *dispatch={};
    if (observe_getter && dispatch && saw_getter)
        dispatch->getter_limited=!getter_alias_work || !getter_effect_work || queue.size==budget;
    if (dispatch && constructor && !dispatch->global && !dispatch->instance && !dispatch->relative && dispatch->receiver<=0 &&
        ((!dispatch->getter && !dispatch->getter_call) || dispatch->slot==member)) {
        dispatch->constructor=constructor;
        dispatch->slot=member;
    }
    if (frame_address) {
        out.complete &= out.stack_base.has_value() && out.values.empty() && out.imports.empty();
        return out;
    }
    if (out.values.empty() && out.imports.empty() && initial.empty() && !input.low && !input.stack && input.reg>=0) {
        compared_target(image,site,input.reg,out,dispatch);
        if (out.complete && !out.values.empty()) {
            if (origin) origin->clear();
            return out;
        }
    }
    if (origin && (origin->empty() || !alternate.empty()) && suffix!=budget && !out.complete && out.values.empty()) {
        const auto &s=queue[suffix];
        const auto reg=ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,static_cast<ZyanU8>(s.source.reg));
        *origin=s.path.describe(std::string(ZydisRegisterGetString(reg))+"@+0x"+hex_rva(s.ip));
    } else if (origin && !alternate.empty()) {
        *origin+=" or "+alternate;
        if (ambiguous) *origin+=", ...";
    }
    // A register can carry a single table load through arbitrary copies.
    // Merged definitions can have separate tables for the same selector.
    if (!unique || !out.imports.empty()) out.byte_table.reset();
    out.complete &= !out.values.empty() || !out.imports.empty();
    if (used_stack_proof && (!out.complete || out.values.size()!=1 || !out.imports.empty())) {
        // The extended frame proof may close one target. Keep the
        // original result when another predecessor stays open.
        if (origin) origin->clear();
        if (dispatch) *dispatch={};
        std::ranges::fill(fixed,FixedTransferSlot{});
        return resolve(image,slots,site,original,origin,entry,dispatch,expression,group_offsets,fixed,false,observe_getter);
    }
    if (unique && out.complete && out.imports.empty() && out.selected.empty()) out.selected=std::move(ranges);
    if (explain && out.complete && out.imports.empty() && out.values.size()==2 && observations>=2 && observations<=evidence.size()) {
        const auto first=std::min(out.values[0],out.values[1]);
        PointerChoice selected;
        unsigned sides=0;
        for (unsigned i=0;i<observations;++i) {
            auto [dest,before,choice]=evidence[i];
            if (choice.test==UINT32_MAX) choice=predicate(before);
            if (choice.test==UINT32_MAX) return out;
            sides |= dest==first ? 1 : 2;
            if (dest!=first) choice.condition^=1;
            if (i && selected!=choice) return out;
            selected=choice;
        }
        if (sides==3) out.first_if=choice_text(image,selected);
    }
    return out;
}
} // namespace dfa::native::xref
