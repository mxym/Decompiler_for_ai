#include "native_noreturn.hpp"
#include "native_pdata.hpp"
#include "native_decode.hpp"
#include "native_unwind.hpp"
#include "native_switch.hpp"
#include "native_function.hpp"
#include "native_function_cfg.hpp"
#include <type_traits>
#include "native_exception.hpp"
#include "native_elf.hpp"
#include "native_xref_step.hpp"
#include <bitset>
#include <cstring>

namespace dfa::native {
// Exported libstdc++ helpers declared noreturn in bits/functexcept.h and
// bits/regex_error.h. Both MinGW and ELF use the complete Itanium name.
// Match the overload exactly. No prefix is enough to stop a path.
std::string_view libstdcpp_throw_abi(std::string_view name) {
    if (!name.starts_with("_ZSt") || name.size()<19 || name.size()>64) return {};
    if (name=="_ZSt16__throw_bad_castv") return "GLIBCXX_3.4";
    if (name=="_ZSt17__throw_bad_allocv") return "GLIBCXX_3.4";
    if (name=="_ZSt18__throw_bad_typeidv") return "GLIBCXX_3.4";
    if (name=="_ZSt19__throw_ios_failurePKc") return "GLIBCXX_3.4";
    if (name=="_ZSt19__throw_ios_failurePKci") return "GLIBCXX_3.4.26";
    if (name=="_ZSt19__throw_logic_errorPKc") return "GLIBCXX_3.4";
    if (name=="_ZSt19__throw_range_errorPKc") return "GLIBCXX_3.4";
    if (name=="_ZSt19__throw_regex_errorNSt15regex_constants10error_typeE") return "GLIBCXX_3.4.15";
    if (name=="_ZSt20__throw_domain_errorPKc") return "GLIBCXX_3.4";
    if (name=="_ZSt20__throw_future_errori") return "GLIBCXX_3.4.14";
    if (name=="_ZSt20__throw_length_errorPKc") return "GLIBCXX_3.4";
    if (name=="_ZSt20__throw_out_of_rangePKc") return "GLIBCXX_3.4";
    if (name=="_ZSt20__throw_system_errori") return "GLIBCXX_3.4.11";
    if (name=="_ZSt21__throw_bad_exceptionv") return "GLIBCXX_3.4";
    if (name=="_ZSt21__throw_runtime_errorPKc") return "GLIBCXX_3.4";
    if (name=="_ZSt22__throw_overflow_errorPKc") return "GLIBCXX_3.4";
    if (name=="_ZSt23__throw_underflow_errorPKc") return "GLIBCXX_3.4";
    if (name=="_ZSt24__throw_invalid_argumentPKc") return "GLIBCXX_3.4";
    if (name=="_ZSt24__throw_out_of_range_fmtPKcz") return "GLIBCXX_3.4.20";
    if (name=="_ZSt25__throw_bad_function_callv") return "GLIBCXX_3.4.14";
    if (name=="_ZSt28__throw_bad_array_new_lengthv") return "GLIBCXX_3.4.29";
    return {};
}

namespace {
constexpr unsigned wrapper_extent=512;
// The larger bound only applies after the cheap terminal pattern
// filter. Keep the common straight-line and trap probes unchanged.
constexpr unsigned branching_extent=4096;

// A tail match selects candidates only. No trap is accepted without a
// separate walk starting at the runtime entry and decoding every edge.
unsigned trap_tail(std::span<const std::uint8_t> code) {
    auto n=static_cast<unsigned>(code.size());
    while (n && code.size()-n<8 && (code[n-1]==0xcc || code[n-1]==0x90)) --n;
    if (n>=2 && code[n-2]==0x0f && code[n-1]==0x0b) return n;
    return n>=5 && n<code.size() && code[n-5]==0xe8 && code[n]==0xcc ? n : 0;
}

struct ControlStep {
    unsigned length=0;
    xref::Kind kind=xref::Linear;
    bool relative=false;
    std::int64_t displacement=0;
};

ControlStep control_step(std::span<const std::uint8_t> bytes,bool closed,std::uint16_t subsystem) {
    if (bytes.size()>=15) {
        const auto window=bytes.first<15>();
        auto step=xref::common_step(window);
        if (!step.length) step=xref::extra_step(window);
        if (step.length) {
            if (step.kind==xref::Return || step.kind==xref::Trap) return {};
            const bool relative=step.kind==xref::Call || step.kind==xref::Jump || step.kind==xref::Conditional;
            return {step.length,step.kind,relative,step.displacement};
        }
    }
    ZydisDecodedInstruction ins;
    if (!intel_decoder().read(bytes,ins,nullptr)) return {};
    if (windows_fastfail(ins,subsystem)) return {ins.length,xref::Trap};
    const auto cat=ins.meta.category;
    if (cat==ZYDIS_CATEGORY_RET || cat==ZYDIS_CATEGORY_SYSRET || cat==ZYDIS_CATEGORY_INTERRUPT ||
        cat==ZYDIS_CATEGORY_SYSTEM || cat==ZYDIS_CATEGORY_SYSCALL || undefined_opcode(ins.mnemonic)) return {};
    if (closed && (cat==ZYDIS_CATEGORY_UINTR || cat==ZYDIS_CATEGORY_VTX || ins.mnemonic==ZYDIS_MNEMONIC_HLT ||
                   ins.meta.branch_type==ZYDIS_BRANCH_TYPE_FAR)) return {};
    const auto kind=cat==ZYDIS_CATEGORY_CALL ? xref::Call : cat==ZYDIS_CATEGORY_UNCOND_BR ? xref::Jump :
                    cat==ZYDIS_CATEGORY_COND_BR ? xref::Conditional : xref::Linear;
    return {ins.length,kind,ins.raw.imm[0].is_relative!=0,ins.raw.imm[0].value.s};
}
}
bool NoReturnCalls::candidate_tail(std::uint32_t entry,std::span<const std::uint8_t> code) const {
    for (auto n=code.size();n;--n) {
        // A final direct CALL can delegate to another verified member.
        // NOP / INT3 padding is not evidence that the callee stops.
        if (n>=5 && code.size()-n<=8 && code[n-5]==0xe8) return true;
        if (n>=2 && code[n-2]==0xcd && code[n-1]==0x29 && windows_user_subsystem(image.pe.subsystem)) return true;
        const auto after=std::int64_t(entry)+static_cast<std::int64_t>(n);
        auto closes=[&](std::int32_t disp,bool jump) {
            const auto dest=after+disp;
            if (dest<0 || dest>=image.pe.image_size) return false;
            if (jump && dest>=entry && std::size_t(dest-entry)<code.size()) return true;
            const auto target=static_cast<std::uint32_t>(dest);
            const auto slot=thunk_slot(target);
            if (classify(slot)!=Stop::None || raise_slot(slot)) return true;
            // A split cold exit can be a CALL in another runtime row.
            // This is only a candidate. closed_member checks its extent,
            // ownership, import and padding independently.
            const auto arm=code_at(target);
            return jump && !arm.empty() && (arm[0]==0xe8 ||
                (arm.size()>=2 && arm[0]==0xff && arm[1]==0x15));
        };
        if (n>=2 && code[n-2]==0xeb && closes(static_cast<std::int8_t>(code[n-1]),true)) return true;
        if (n>=5 && (code[n-5]==0xe8 || code[n-5]==0xe9) &&
            closes(xref::detail::signed32(code.data()+n-4),code[n-5]==0xe9)) return true;
        if (n>=6 && code[n-6]==0xff && (code[n-5]==0x15 || code[n-5]==0x25)) {
            const auto slot=after+xref::detail::signed32(code.data()+n-4);
            if (classify(slot)!=Stop::None || raise_slot(slot)) return true;
        }
        if (code[n-1]!=0x90 && code[n-1]!=0xcc) break;
    }
    // MSVC can leave restore instructions after a throwing call. Filter
    // by an exact import in the suffix. Only the walk can prove reachability.
    if (code.size()<5 || (slots->raises.empty() && slots->unwinds.empty())) return false;
    const auto suffix=code.last(std::min<std::size_t>(48,code.size()));
    for (std::size_t i=0;i+5<=suffix.size();++i) {
        if (suffix[i]==0xe8) {
            const auto target=std::int64_t(entry)+std::int64_t(code.size()-suffix.size()+i+5)+
                              xref::detail::signed32(suffix.data()+i+1);
            if (target>=0 && target<image.pe.image_size) {
                const auto slot=thunk_slot(static_cast<std::uint32_t>(target));
                if (classify(slot)==Stop::Unwind || raise_slot(slot)) return true;
            }
        } else if (suffix[i]==0xff && i+6<=suffix.size() && suffix[i+1]==0x15) {
            const auto slot=std::int64_t(entry)+std::int64_t(code.size()-suffix.size()+i+6)+
                            xref::detail::signed32(suffix.data()+i+2);
            if (classify(slot)==Stop::Unwind || raise_slot(slot)) return true;
        }
    }
    return false;
}

NoReturnCalls::NoReturnCalls(const Image &input,bool whole_image) : image(input) {
    if (!whole_image || image.is_elf()) return;
    slots=&image.nonreturning_imports();
    if (slots->empty() && !windows_user_subsystem(image.pe.subsystem)) return;
    pages.resize((std::uint64_t(image.pe.image_size)+65535)/65536);
    for (const auto &section : image.pe.sections) {
        if (!(section.characteristics & 0x20000000u)) continue;
        const auto mapped = image.at(section.rva, true);
        if (image.contiguous_code(section.rva, mapped.size())) {
            text_rva = section.rva;
            text = mapped;
        }
        break;
    }
    if (slots->exits.empty()) return;
    // The global walk sees hundreds of thousands of ordinary functions. Mark
    // potential branch proofs in one pass over unwind rows in address order.
    const RuntimeTable rows(image);
    std::span<const std::uint8_t> code;
    std::uint32_t base=0;
    for (std::size_t i=0;i<rows.size()/12;++i) {
        const auto *row=rows.row(i);
        std::uint32_t start,end;
        std::memcpy(&start,row,4);
        std::memcpy(&end,row+4,4);
        if ((start&15) || end<=start || end>image.pe.image_size || end-start>branching_extent) continue;
        if (start<base || end-base>code.size()) {
            base=start;
            code=image.physical_at(start,true);
            if (image.windows && end-start>code.size()) code=image.at(start,true);
            if (!image.dump) for (const auto &s : image.pe.sections)
                if ((s.characteristics&0x20000000u) && s.rva>start && s.rva-start<code.size())
                    code=code.first(s.rva-start);
        }
        if (end-base>code.size()) continue;
        const auto body=code.subspan(start-base,end-start);
        if (!candidate_tail(start,body) && !trap_tail(body)) continue;
        auto &page=pages[start>>16];
        if (!page) page=std::make_unique<Page>();
        page->possible_branching.set((start&65535)>>4);
    }
}

NoReturnCalls::Stop NoReturnCalls::classify(std::int64_t slot) const {
    if (slot<0 || slot>=image.pe.image_size) return Stop::None;
    const auto addr=static_cast<std::uint32_t>(slot);
    if (std::binary_search(slots->exits.begin(),slots->exits.end(),addr)) return Stop::Exit;
    if (std::binary_search(slots->unwinds.begin(),slots->unwinds.end(),addr)) return Stop::Unwind;
    return Stop::None;
}

bool NoReturnCalls::raise_slot(std::int64_t slot) const {
    return slot>=0 && slot<image.pe.image_size && !slots->raises.empty() &&
           std::binary_search(slots->raises.begin(),slots->raises.end(),static_cast<std::uint32_t>(slot));
}

// RaiseException itself can return. Prove EXCEPTION_NONCONTINUABLE on
// every edge entering this particular transfer. The exception code alone
// is never such a proof. The extra wrapper check also requires every
// normal path to end in an MSVC exception, not just one reachable arm.
bool NoReturnCalls::noncontinuable(std::uint32_t site,bool cpp_wrapper) const {
    const auto owner=image.runtime_piece(site);
    if (!owner || owner->begin!=owner->entry || owner->end!=owner->entry_end ||
        owner->end-owner->begin>branching_extent || !owner->win64_unwind ||
        (cpp_wrapper && owner->handler_data)) return false;
    const auto entry=owner->begin, size=owner->end-entry;
    auto code=code_at(entry);
    if (code.size()<size || !image.contiguous_code(entry,size)) return false;
    code=code.first(size);
    enum : unsigned { Noncontinuable=1, Cxx=2 };
    const auto need=cpp_wrapper ? Noncontinuable|Cxx : unsigned(Noncontinuable);
    struct Work { unsigned off, known; };
    std::vector<Work> todo{{0,0}};
    if (owner->handler_data) {
        const auto paths=ExceptionRootScan(image).get(*owner,false);
        if (!paths.seh_roots && !paths.msvc_roots) return false;
        for (const auto &p:paths.paths) {
            if (p.entry>=entry && p.entry<owner->end) todo.push_back({p.entry-entry,0});
            if (p.kind=="catch" && p.continuations.empty()) return false;
            for (const auto pc:p.continuations) {
                if (pc<entry || pc>=owner->end) return false;
                todo.push_back({pc-entry,0});
            }
        }
    }
    std::vector<std::uint8_t> seen(size,0);
    unsigned fuel=2048;
    bool reached=false;
    while (!todo.empty()) {
        auto [off,known]=todo.back();
        todo.pop_back();
        while (off<size) {
            if (!fuel-- || seen[off]==0xff) return false;
            if (seen[off]&(1u<<known)) break;
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT];
            if (!intel_decoder().read_data_selected(code.subspan(off),ins,ops) ||
                ins.meta.branch_type==ZYDIS_BRANCH_TYPE_FAR) return false;
            const auto next=off+ins.length;
            if (!seen[off]) for (auto i=off+1;i<next;++i) {
                if (seen[i]) return false;
                seen[i]=0xff;
            }
            seen[off]|=std::uint8_t(1u<<known);
            const auto cat=ins.meta.category;
            if (entry+off==site) {
                if ((known&need)!=need || (cat!=ZYDIS_CATEGORY_CALL && cat!=ZYDIS_CATEGORY_UNCOND_BR)) return false;
                reached=true;
                break;
            }
            if (cat==ZYDIS_CATEGORY_RET) {
                if (cpp_wrapper) return false;
                break;
            }
            if (cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR) {
                const auto dst=std::int64_t(next)+ins.raw.imm[0].value.s;
                if (!ins.raw.imm[0].is_relative || dst<0 || dst>=size ||
                    ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN) return false;
                todo.push_back({static_cast<unsigned>(dst),known});
                if (cat==ZYDIS_CATEGORY_UNCOND_BR) break;
            } else if (cat==ZYDIS_CATEGORY_CALL) {
                known=0;
            } else if (cat==ZYDIS_CATEGORY_INTERRUPT || cat==ZYDIS_CATEGORY_SYSTEM ||
                       cat==ZYDIS_CATEGORY_SYSCALL || terminal_instruction(ins,image.pe.subsystem)) return false;
            else {
                for (unsigned i=0;i<ins.operand_count;++i) {
                    const auto &v=ops[i];
                    if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) || v.type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
                    const auto reg=gpr_number(v.reg.value);
                    if (reg==1) known&=~Cxx;
                    if (reg==2) known&=~Noncontinuable;
                }
                if (ins.operand_count_visible==2 && ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                    const auto r=ops[0].reg.value;
                    if ((r==ZYDIS_REGISTER_EDX || r==ZYDIS_REGISTER_RDX || r==ZYDIS_REGISTER_DX ||
                         r==ZYDIS_REGISTER_DL) && (ops[1].imm.value.u&1u) &&
                        (ins.mnemonic==ZYDIS_MNEMONIC_MOV || ins.mnemonic==ZYDIS_MNEMONIC_OR))
                        known|=Noncontinuable;
                    if ((r==ZYDIS_REGISTER_ECX || r==ZYDIS_REGISTER_RCX) &&
                        ins.mnemonic==ZYDIS_MNEMONIC_MOV && std::uint32_t(ops[1].imm.value.u)==0xe06d7363u)
                        known|=Cxx;
                }
            }
            if (next>=size) return false;
            off=next;
        }
    }
    return reached;
}

NoReturnCalls::Stop NoReturnCalls::at_transfer(std::uint32_t site,std::int64_t slot) const {
    if (raise_slot(slot) && noncontinuable(site)) return Stop::Unwind;
    return classify(slot);
}

bool NoReturnCalls::returns_twice(std::uint32_t ip,std::optional<std::uint32_t> direct) {
    if (!slots) slots=&image.nonreturning_imports();
    if (slots->setjmps.empty()) return false;
    const auto slot=image.is_elf() ? elf_slot(ip,direct) : direct ? thunk_slot(*direct) : transfer_slot(ip,false);
    return slot>=0 && slot<image.pe.image_size &&
           std::binary_search(slots->setjmps.begin(),slots->setjmps.end(),static_cast<std::uint32_t>(slot));
}

bool NoReturnCalls::cpp_throw_wrapper(std::uint32_t entry) {
    if (!slots) slots=&image.nonreturning_imports();
    if (slots->raises.empty()) return false;
    const auto row=image.runtime_piece(entry);
    if (!row || row->entry!=entry || row->begin!=entry || row->handler_data ||
        row->end-entry>wrapper_extent || !throw_leaves_frame(image,entry,row->end)) return false;
    auto bytes=code_at(entry);
    if (bytes.size()<row->end-entry) return false;
    bytes=bytes.first(row->end-entry);
    for (auto pc=entry;!bytes.empty();) {
        ZydisDecodedInstruction ins;
        if (!intel_decoder().read(bytes,ins,nullptr)) return false;
        if (ins.mnemonic==ZYDIS_MNEMONIC_CALL) {
            auto slot=transfer_slot(pc,false);
            if (ins.raw.imm[0].is_relative) {
                const auto dest=std::int64_t(pc)+ins.length+ins.raw.imm[0].value.s;
                if (dest>=0 && dest<image.pe.image_size) slot=thunk_slot(std::uint32_t(dest));
            }
            if (raise_slot(slot) && noncontinuable(pc,true)) return true;
        }
        bytes=bytes.subspan(ins.length);
        pc+=ins.length;
    }
    return false;
}

std::int64_t NoReturnCalls::transfer_slot(std::uint32_t ip, bool jump) const {
    const auto bytes=code_at(ip);
    const auto transfer=xref::near_transfer(bytes);
    if (transfer.length) {
        if (transfer.reg>=0 || transfer.call==jump) return -1;
        return std::int64_t(ip)+transfer.length+xref::detail::signed32(bytes.data()+transfer.length-4);
    }
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    if (!intel_decoder().read(bytes,ins,ops) ||
        ins.mnemonic!=(jump ? ZYDIS_MNEMONIC_JMP : ZYDIS_MNEMONIC_CALL)) return -1;
    const auto &v=ops[0];
    if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.size!=64 || v.mem.base!=ZYDIS_REGISTER_RIP ||
        v.mem.index!=ZYDIS_REGISTER_NONE || v.mem.segment==ZYDIS_REGISTER_FS || v.mem.segment==ZYDIS_REGISTER_GS) return -1;
    return std::int64_t(ip)+ins.length+v.mem.disp.value;
}

NoReturnCalls::Stop NoReturnCalls::through_slot(std::uint32_t ip, bool jump) const {
    return classify(transfer_slot(ip,jump));
}

// Accept the imported call itself or the first jump of a normal PLT
// entry. Never follow another local jump or a register transfer.
std::int64_t NoReturnCalls::elf_slot(std::uint32_t ip,std::optional<std::uint32_t> direct) const {
    if (!direct) return transfer_slot(ip,false);
    auto target=*direct;
    auto bytes=code_at(target);
    if (bytes.size()>=4 && !std::memcmp(bytes.data(),"\xf3\x0f\x1e\xfa",4)) {
        target+=4;
        bytes=code_at(target);
    }
    if (bytes.empty() || (bytes[0]!=0xff && bytes[0]!=0xf2)) return -1;
    return transfer_slot(target,true);
}

// Both bodies have exact independent boundaries. A local helper must be
// one straight-line block ending in a versioned, process-terminating
// import. An exception transfer is insufficient: a local catch may return.
bool NoReturnCalls::elf_wrapper(std::uint32_t entry,std::int64_t witness) const {
    if (slots->exits.empty()) return false;
    const auto range=image.function_range(entry);
    if (!range || range->first!=entry || range->second-entry>128 ||
        (entry<elf_caller.second && elf_caller.first<range->second)) return false;
    auto bytes=code_at(entry);
    if (bytes.size()<range->second-entry) return false;
    if (witness>=0) {
        const auto frame=plain_elf_frame(image,entry,range->second);
        if (!frame || !frame->standard_cfa || !image.readonly_section(entry,range->second-entry,true) ||
            !image.loader_unchanged(entry,range->second-entry)) return false;
    }
    bytes=bytes.first(range->second-entry);
    const auto gpr=[](const ZydisDecodedOperand &v) {
        if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || v.size<32) return false;
        const auto r=ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,v.reg.value);
        return r>=ZYDIS_REGISTER_RAX && r<=ZYDIS_REGISTER_R15 && r!=ZYDIS_REGISTER_RSP;
    };
    bool caught=false;
    unsigned stack=0;
    for (unsigned n=0;n<24 && !bytes.empty();++n) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!intel_decoder().read(bytes,ins,ops)) return false;
        const auto ip=range->second-static_cast<std::uint32_t>(bytes.size());
        bytes=bytes.subspan(ins.length);
        const auto m=ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_ENDBR64) continue;
        if (m==ZYDIS_MNEMONIC_CALL) {
            if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_width!=64 || stack%16!=8) return false;
            std::optional<std::uint32_t> target;
            if (ins.raw.imm[0].is_relative) {
                const auto address=std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s;
                if (address<0 || address>=image.pe.image_size) return false;
                target=static_cast<std::uint32_t>(address);
            }
            const auto slot=elf_slot(ip,target);
            if (bytes.empty()) return (witness<0 || slot==witness) && classify(slot)==Stop::Exit;
            if (witness>=0 || caught || !slots->begin_catch || *slots->begin_catch!=slot) return false;
            caught=true;
            continue;
        }
        if (m==ZYDIS_MNEMONIC_PUSH || m==ZYDIS_MNEMONIC_POP) {
            if (ins.operand_count_visible!=1 || !gpr(ops[0]) || ops[0].size!=64) return false;
            if (m==ZYDIS_MNEMONIC_PUSH) stack+=8;
            else if (stack>=8) stack-=8;
            else return false;
            continue;
        }
        if (ins.operand_count_visible!=2) return false;
        const auto &a=ops[0],&b=ops[1];
        if (m==ZYDIS_MNEMONIC_SUB && a.type==ZYDIS_OPERAND_TYPE_REGISTER && a.reg.value==ZYDIS_REGISTER_RSP &&
            b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && b.imm.value.u<=4096) {
            stack+=static_cast<unsigned>(b.imm.value.u);
            continue;
        }
        if (!gpr(a)) return false;
        if (m==ZYDIS_MNEMONIC_LEA && b.type==ZYDIS_OPERAND_TYPE_MEMORY) continue;
        if (m==ZYDIS_MNEMONIC_MOV && (gpr(b) || b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE)) continue;
        if (m==ZYDIS_MNEMONIC_XOR && gpr(b) && a.reg.value==b.reg.value) continue;
        return false;
    }
    return false;
}

namespace {
constexpr unsigned elf_extent=1024;
using Boundaries=std::bitset<elf_extent>;

// A linker can resolve an optional weak reference to a null address.
// A literal assignment, its zero test and the immediately following Jcc
// must prove that execution skips the call. Forbid any later branch
// entering halfway through this sequence when checking all targets.
bool skipped_call(std::span<const std::uint8_t> code,Boundaries &starts,unsigned call,unsigned after) {
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    unsigned begin=call;
    const auto previous=[&] {
        const auto end=begin;
        if (!begin) return false;
        do { --begin; } while (begin && !starts[begin]);
        return starts[begin] && intel_decoder().read(code.subspan(begin,end-begin),ins,ops) &&
               ins.length==end-begin;
    };
    if (!previous() || (ins.mnemonic!=ZYDIS_MNEMONIC_JZ && ins.mnemonic!=ZYDIS_MNEMONIC_JNZ) ||
        !ins.raw.imm[0].is_relative || ins.raw.imm[0].value.s!=after-call) return false;
    const auto branch=begin;
    const bool zero=ins.mnemonic==ZYDIS_MNEMONIC_JZ;
    if (!previous() || ins.mnemonic!=ZYDIS_MNEMONIC_TEST || ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || ops[0].reg.value!=ops[1].reg.value ||
        ops[0].size<32) return false;
    const auto test=begin;
    const auto reg=ops[0].reg.value;
    if (!previous() || ins.operand_count_visible!=2 || ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        (ops[0].reg.value!=reg && !(ops[0].size==32 &&
            ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,ops[0].reg.value)==reg))) return false;
    if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
        if ((ops[1].imm.value.u==0)!=zero) return false;
    } else if (ins.mnemonic!=ZYDIS_MNEMONIC_XOR || !zero || ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
               ops[1].reg.value!=ops[0].reg.value) return false;
    starts.reset(test).reset(branch).reset(call);
    return true;
}
}

// A separate cold frame may consist entirely of one terminal import
// call. Its initial CFA can still describe the surrounding function.
bool NoReturnCalls::elf_cold_exit(std::uint32_t entry) const {
    const auto arm=image.function_range(entry);
    if (!arm || arm->first!=entry || arm->second-entry>15 ||
        !image.readonly_section(entry,arm->second-entry,true) || !plain_elf_frame(image,entry,arm->second))
        return false;
    ZydisDecodedInstruction last;
    if (!intel_decoder().read(code_at(entry),last,nullptr) || last.length!=arm->second-entry ||
        last.mnemonic!=ZYDIS_MNEMONIC_CALL || last.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
        last.operand_width!=64) return false;
    std::optional<std::uint32_t> dest;
    if (last.raw.imm[0].is_relative) {
        const auto target=std::int64_t(arm->second)+last.raw.imm[0].value.s;
        if (target<0 || target>=image.pe.image_size) return false;
        dest=static_cast<std::uint32_t>(target);
    }
    return classify(elf_slot(entry,dest))==Stop::Exit;
}

// An indexed frame without a personality has no local exceptional return
// edge. Check every byte, even after a jump or a call to a known exit. All
// ordinary calls may return. Every branch must stay on a decoded boundary.
// This leaves at most one obligation per frame, its final direct call.
NoReturnCalls::ElfEnd NoReturnCalls::elf_chain(std::uint32_t entry) const {
    std::array<std::uint32_t,8> chain;
    std::optional<std::uint32_t> cold_arm;
    for (unsigned index=0;index<chain.size();++index) {
        chain[index]=entry;
        const auto range=image.function_range(entry);
        if (!range || range->first!=entry) return ElfEnd::Unknown;
        const auto end=range->second,size=end-entry;
        if (!size || size>elf_extent || !image.readonly_section(entry,size,true)) return ElfEnd::Unknown;
        const auto code=code_at(entry);
        if (code.size()<size) return ElfEnd::Unknown;
        // Only a filter. Never infer instruction boundaries from a suffix.
        if (!(size>=2 && code[size-2]==0xeb) &&
            !(size>=5 && (code[size-5]==0xe8 || code[size-5]==0xe9)) &&
            !(size>=6 && code[size-6]==0xff && code[size-5]==0x15)) return ElfEnd::Unknown;
        const auto frame=plain_elf_frame(image,entry,end);
        if (!frame || !frame->standard_cfa) return ElfEnd::Unknown;
        // Reject a cold fragment whose FDE changes CFA rules at offset
        // zero. It cannot be treated as a normal ABI call entry.
        const auto rules=frame->program;
        const auto first=std::find_if(rules.begin(),rules.end(),[](auto op){return op!=0;});
        if (first!=rules.end() && (*first<0x41 || *first>=0x80)) return ElfEnd::Unknown;

        Boundaries starts,targets;
        unsigned depth=0,body=0,forward=0;
        bool loop=false,resuming=false;
        std::optional<std::uint32_t> next;
        for (unsigned off=0;off<size;) {
            starts.set(off);
            const auto ip=entry+off;
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
            if (!intel_decoder().read(code.subspan(off,size-off),ins,ops)) return ElfEnd::Unknown;
            off+=ins.length;
            const auto m=ins.mnemonic;
            const auto cat=ins.meta.category;
            // A trap may stop or resume. Only cross a trap sequence when
            // the following instruction also has a separate incoming edge.
            if (m==ZYDIS_MNEMONIC_INT3 || m==ZYDIS_MNEMONIC_UD2) {
                resuming=true;
                continue;
            }
            if (resuming && !targets[ip-entry]) return ElfEnd::Unknown;
            resuming=false;
            if (cat==ZYDIS_CATEGORY_COND_BR || m==ZYDIS_MNEMONIC_JMP) {
                if (!ins.raw.imm[0].is_relative || ins.meta.branch_type==ZYDIS_BRANCH_TYPE_FAR ||
                    m==ZYDIS_MNEMONIC_XBEGIN) return ElfEnd::Unknown;
                const auto to=std::int64_t(off)+ins.raw.imm[0].value.s;
                if (to<0 || to>=size) {
                    const auto target=std::int64_t(entry)+to;
                    if (depth%16!=8 || target<0 || target>=image.pe.image_size) return ElfEnd::Unknown;
                    if (cat==ZYDIS_CATEGORY_COND_BR) {
                        // The exact cold arm ends in a trusted imported
                        // exit; still prove the unmodified local continuation.
                        const auto cold=static_cast<std::uint32_t>(target);
                        if (off==size || (cold_arm && *cold_arm!=cold)) return ElfEnd::Unknown;
                        if (!cold_arm && !elf_cold_exit(cold)) return ElfEnd::Unknown;
                        cold_arm=cold;
                        continue;
                    }
                    if (off!=size || m!=ZYDIS_MNEMONIC_JMP || (targets & ~starts).any())
                        return ElfEnd::Unknown;
                    return elf_cold_exit(static_cast<std::uint32_t>(target)) ? ElfEnd::Imported : ElfEnd::Unknown;
                }
                if (to<body) return ElfEnd::Unknown;
                targets.set(static_cast<unsigned>(to));
                forward=std::max(forward,static_cast<unsigned>(to));
                if (off==size) loop=m==ZYDIS_MNEMONIC_JMP;
                continue;
            }
            if (m==ZYDIS_MNEMONIC_CALL) {
                if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_width!=64 ||
                    depth%16!=8) return ElfEnd::Unknown;
                std::optional<std::uint32_t> dest;
                if (ins.raw.imm[0].is_relative) {
                    const auto to=std::int64_t(entry)+off+ins.raw.imm[0].value.s;
                    if (to<0 || to>=image.pe.image_size || code_at(static_cast<std::uint32_t>(to)).empty()) {
                        if (off<size && skipped_call(code,starts,ip-entry,off)) continue;
                        return ElfEnd::Unknown;
                    }
                    if (to>entry && to<end) return ElfEnd::Unknown;
                    dest=static_cast<std::uint32_t>(to);
                }
                if (off<size) continue;
                if ((targets & ~starts).any()) return ElfEnd::Unknown;
                const auto slot=elf_slot(ip,dest);
                // Every member so far has a plain zR frame. There is no
                // local landing pad to convert unwinding into a return.
                if (slot>=0) return classify(slot)!=Stop::None ? ElfEnd::Imported : ElfEnd::Unknown;
                next=dest;
                continue;
            }
            if (off==size) return ElfEnd::Unknown;
            // A forward branch must not skip a stack adjustment. After
            // adjusting the stack, reject a back edge that repeats it.
            if (m==ZYDIS_MNEMONIC_PUSH || m==ZYDIS_MNEMONIC_POP) {
                if (ip-entry<forward || ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || ops[0].size!=64 ||
                    ops[0].reg.value==ZYDIS_REGISTER_RSP) return ElfEnd::Unknown;
                if (m==ZYDIS_MNEMONIC_PUSH) depth+=8;
                else if (depth>=8) depth-=8;
                else return ElfEnd::Unknown;
                body=off;
                continue;
            }
            if (m==ZYDIS_MNEMONIC_SUB && ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                ops[0].reg.value==ZYDIS_REGISTER_RSP && ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                if (ip-entry<forward || ops[1].imm.value.u>65536) return ElfEnd::Unknown;
                depth+=static_cast<unsigned>(ops[1].imm.value.u);
                body=off;
                continue;
            }
            if (m==ZYDIS_MNEMONIC_ENDBR64 || m==ZYDIS_MNEMONIC_NOP) continue;
            switch (cat) {
            case ZYDIS_CATEGORY_BINARY: case ZYDIS_CATEGORY_BITBYTE: case ZYDIS_CATEGORY_CMOV:
            case ZYDIS_CATEGORY_DATAXFER: case ZYDIS_CATEGORY_LOGICAL: case ZYDIS_CATEGORY_LOGICAL_FP:
            case ZYDIS_CATEGORY_SETCC: case ZYDIS_CATEGORY_SHIFT: case ZYDIS_CATEGORY_STRINGOP:
            case ZYDIS_CATEGORY_SSE: case ZYDIS_CATEGORY_AVX: case ZYDIS_CATEGORY_MMX: break;
            default: if (m!=ZYDIS_MNEMONIC_LEA) return ElfEnd::Unknown;
            }
            for (unsigned i=0;i<ins.operand_count_visible;++i) {
                const auto &op=ops[i];
                if (op.type==ZYDIS_OPERAND_TYPE_REGISTER && (op.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
                    ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,op.reg.value)==ZYDIS_REGISTER_RSP)
                    return ElfEnd::Unknown;
            }
        }
        if ((targets & ~starts).any()) return ElfEnd::Unknown;
        const auto closed=cold_arm ? ElfEnd::Imported : ElfEnd::Closed;
        if (loop) return closed;
        if (!next) return ElfEnd::Unknown;
        for (unsigned i=0;i<=index;++i) if (chain[i]==*next) return closed;
        entry=*next;
    }
    return ElfEnd::Unknown;
}

NoReturnCalls::ElfEnd NoReturnCalls::elf_end(std::uint32_t entry) const {
    auto &cache=slots->proof(entry);
    const auto value=cache.load(std::memory_order_relaxed);
    if (value && (value>>8)==entry) return static_cast<ElfEnd>(value&255);
    auto result=elf_chain(entry);
    if (result==ElfEnd::Unknown && elf_runtime_exit(entry)) result=ElfEnd::Imported;
    cache.store((std::uint64_t(entry)<<8)|static_cast<unsigned>(result),std::memory_order_relaxed);
    return result;
}

std::int64_t NoReturnCalls::thunk_slot(std::uint32_t target) const {
    for (unsigned i=0;i<5;++i) {
        const auto bytes=code_at(target);
        if (bytes.empty()) return -1;
        if (bytes[0]==0xff || (bytes.size()>=2 && (bytes[0]&0xf0)==0x40 && bytes[1]==0xff))
            return transfer_slot(target,true);
        if (bytes.size()>=4 && std::memcmp(bytes.data(),"\xf3\x0f\x1e\xfa",4)==0) { target+=4; continue; }
        if (bytes[0]!=0xeb && bytes[0]!=0xe9) return -1;
        const unsigned length=bytes[0]==0xeb ? 2 : 5;
        if (bytes.size()<length) return -1;
        const auto disp=length==2 ? static_cast<std::int8_t>(bytes[1]) : xref::detail::signed32(bytes.data()+1);
        const auto next=std::int64_t(target)+length+disp;
        if (next<0 || next>=image.pe.image_size) return -1;
        target=static_cast<std::uint32_t>(next);
    }
    return -1;
}

NoReturnCalls::Stop NoReturnCalls::thunk(std::uint32_t target) const {
    return classify(thunk_slot(target));
}

// A conditional jump can land in the middle of a different unwind row.
// Read from the exact destination, not from that row's entry. Only admit
// straight-line argument setup followed by a known nonreturning import.
// No instruction before the call may consume incoming arithmetic flags.
NoReturnCalls::BranchExit NoReturnCalls::branch_exit(std::uint32_t target,unsigned &budget) {
    if (!budget || !image.has_imports()) return {};
    if (!slots) slots=&image.nonreturning_imports();
    if (slots->empty()) return {};
    const auto block=code_at(target);
    bool stack=false;
    unsigned off=0;
    for (unsigned n=0;n<8 && budget && off<block.size();++n) {
        --budget;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!intel_decoder().read(block.subspan(off),ins,ops) ||
            (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_NOTRACK|ZYDIS_ATTRIB_HAS_BND)) ||
            (ins.cpu_flags && ins.cpu_flags->tested)) return {};
        const auto m=ins.mnemonic;
        const auto ip=target+off;
        off+=ins.length;
        if (m==ZYDIS_MNEMONIC_CALL && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR) {
            if (!image.contiguous_code(target,off)) return {};
            std::optional<std::uint32_t> direct;
            if (ins.raw.imm[0].is_relative) {
                const auto dest=std::int64_t(target)+off+ins.raw.imm[0].value.s;
                if (dest<0 || dest>=image.pe.image_size) return {};
                direct=static_cast<std::uint32_t>(dest);
            }
            const auto slot=image.is_elf() ? elf_slot(ip,direct) : direct ? thunk_slot(*direct) : transfer_slot(ip,false);
            if (at_transfer(ip,slot)==Stop::None) return {};
            return {static_cast<std::uint32_t>(slot),stack};
        }
        if (m==ZYDIS_MNEMONIC_ENDBR64 || m==ZYDIS_MNEMONIC_NOP) continue;
        if (ins.operand_count_visible!=2 || ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            (ops[0].size!=32 && ops[0].size!=64)) return {};
        const auto reg=ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,ops[0].reg.value);
        if (reg!=ZYDIS_REGISTER_RAX && reg!=ZYDIS_REGISTER_RCX && reg!=ZYDIS_REGISTER_RDX &&
            reg!=ZYDIS_REGISTER_R8 && reg!=ZYDIS_REGISTER_R9 &&
            !(image.sysv_abi() && (reg==ZYDIS_REGISTER_RDI || reg==ZYDIS_REGISTER_RSI))) return {};
        // The exit itself stays known even if argument setup uses the
        // caller's stack. Only a frame-elision proof needs this fact.
        if (m==ZYDIS_MNEMONIC_LEA && ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY) {
            stack|=gpr_number(ops[1].mem.base)==4 || gpr_number(ops[1].mem.index)==4;
            continue;
        }
        if (ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER) stack|=gpr_number(ops[1].reg.value)==4;
        if (m==ZYDIS_MNEMONIC_MOV && (ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER ||
                                     ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)) continue;
        if (m==ZYDIS_MNEMONIC_XOR && ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            ops[0].reg.value==ops[1].reg.value) continue;
        return {};
    }
    return {};
}

// A branching wrapper may converge on an exit or a closed loop. Follow both
// successors. Ordinary calls may return. Any reachable RET, unknown tail,
// overlap, undecodable instruction or fall-through out of the range defeats
// the proof. The cheap tail check only selects candidates for this extra walk.
NoReturnCalls::Stop NoReturnCalls::closed_wrapper(std::uint32_t entry) const {
    if (!slots->exits.empty() && !pages.empty() && !(entry&15)) {
        const auto &page=pages[entry>>16];
        if (!page || !page->possible_branching[(entry&65535)>>4]) return Stop::None;
    }
    // Each body can have at most one pending final call. A back edge
    // closes the group only after *all* local successors in every member
    // have been checked. At least one real terminal path must exist.
    std::array<std::uint32_t,4> chain;
    Stop effect=Stop::None;
    for (unsigned i=0;i<chain.size();++i) {
        chain[i]=entry;
        std::optional<std::uint32_t> next;
        const auto row=image.runtime_piece(entry);
        if (!row || row->begin!=entry) return Stop::None;
        // A large diagnostic helper can dispatch before its final
        // longjmp/abort. Reuse the closed local switch proof. Never
        // cross a handler, unknown target or provisional table here.
        const bool valid=row->end-entry>wrapper_extent ?
            closed_member<true>(entry,i!=0,next,effect) :
            closed_member<false>(entry,i!=0,next,effect);
        if (!valid) return Stop::None;
        if (!next) return !i && effect==Stop::None ? Stop::Exit : effect;
        for (unsigned j=0;j<=i;++j) if (chain[j]==*next) return effect;
        entry=*next;
    }
    return Stop::None;
}

// Keep the larger proof local to the retry of a provisional jump table.
// Do not promote it to an image-wide property or walk another callee.
bool NoReturnCalls::ends_switch_arm(std::uint32_t target) {
    if (image.is_elf() || image.sysv_abi()) return false;
    if (!slots) slots=&image.nonreturning_imports();
    Stop effect=Stop::None;
    std::optional<std::uint32_t> next;
    // As with closed_wrapper, a closed cycle also has no normal return.
    return closed_member<true>(target,false,next,effect) && !next && effect!=Stop::Unwind;
}

template<bool dispatch>
bool NoReturnCalls::closed_member(std::uint32_t entry,bool nested,
                                  std::optional<std::uint32_t> &next,Stop &effect) const {
    const auto range=image.runtime_piece(entry);
    constexpr unsigned limit=dispatch ? branching_extent : wrapper_extent;
    if (!range || range->begin!=entry || range->end-entry>limit) return false;
    const auto size=range->end-entry;
    if (dispatch && (range->entry!=entry || range->entry_end!=range->end || !range->win64_unwind)) return false;
    const auto code=code_at(entry);
    if (code.size()<size || !image.contiguous_code(entry,size) || !candidate_tail(entry,code.first(size))) return false;
    // A compiler can split a cold arm into a separate runtime row. Only
    // cross to an independent, disjoint entry containing a single call to
    // a known process exit. In particular, do not follow arbitrary helpers
    // or propagate a throw back through a possible exception handler.
    const auto exit_block=[&](std::uint32_t target) {
        if (range->handler_data || range->entry!=entry || range->entry_end!=range->end) return false;
        const auto arm=image.runtime_piece(target);
        if (!arm || arm->begin!=target || arm->entry!=target || arm->end!=arm->entry_end ||
            arm->handler_data || (target<range->end && arm->end>entry)) return false;
        const auto n=arm->end-target;
        const auto bytes=code_at(target);
        if (n<5 || n>14 || bytes.size()<n || !image.contiguous_code(target,n)) return false;
        const unsigned len=bytes[0]==0xe8 ? 5 : 6;
        if (n<len || n-len>8 ||
            !std::all_of(bytes.begin()+len,bytes.begin()+n,[](auto b){return b==0x90;})) return false;
        if (len==6) return bytes[0]==0xff && bytes[1]==0x15 && through_slot(target,false)==Stop::Exit;
        const auto dest=std::int64_t(target)+len+xref::detail::signed32(bytes.data()+1);
        return dest>=0 && dest<image.pe.image_size && thunk(static_cast<std::uint32_t>(dest))==Stop::Exit;
    };
    bool resumed=false;
    const auto record=[&](Stop stop) {
        if (stop==Stop::Unwind || effect==Stop::None) effect=stop;
    };
    std::bitset<limit> starts, occupied;
    std::array<unsigned,96> pending;
    unsigned top=1, fuel=dispatch ? 512 : 96;
    std::bitset<limit> entries,guards;
    unsigned dispatches=0;
    pending[0]=0;
    // A destructor is not a catch. Prove that the helper cannot return
    // even when control enters *any* protected landing pad. Roots come
    // only from a verified personality and an action table without catches.
    // They share the instruction-boundary checks and the work budget of
    // the ordinary path. A returning cleanup or an overlap invalidates it.
    const bool cleanup=range->handler_data!=0;
    if (cleanup) {
        if (!range->win64_unwind || !range->handler || range->entry!=entry ||
            range->entry_end!=range->end || image.pe.exception.size%12 ||
            RuntimeTable(image).size()!=image.pe.exception.size) return false;
        const auto frame=image.fixed_stack_allocation(range->end-1);
        if (!frame || frame->begin!=entry || frame->end!=range->end) return false;
        const auto roots=ExceptionRootScan(image).gnu_cleanup(*range);
        if (!roots.gnu_roots || !roots.cleanup_only || roots.paths.empty()) return false;
        for (const auto &site:roots.paths) {
            if (site.entry<frame->body || site.entry>=range->end ||
                site.begin<entry || site.begin>=site.end || site.end>range->end) return false;
            const auto pad=site.entry-entry;
            if (entries[pad]) continue;
            if (top==pending.size()) return false;
            entries.set(pad);
            pending[top++]=pad;
        }
    }
    while (top) {
        auto off=pending[--top];
        for (;;) {
            if (off>=size) return false;
            if (starts[off]) break;
            if (!fuel || occupied[off]) return false;
            --fuel;
            // A breakpoint can resume. Require its continuation to close
            // as well, and reject any local handler or ambiguous record.
            const bool breakpoint=code[off]==0xcc;
            resumed|=breakpoint;
            const auto step=breakpoint ? ControlStep{1} : control_step(code.subspan(off),true,image.pe.subsystem);
            if (!step.length || step.length>size-off) return false;
            starts.set(off);
            for (unsigned i=0;i<step.length;++i) {
                if (occupied[off+i]) return false;
                occupied.set(off+i);
            }
            const auto after=off+step.length;
            if (step.kind==xref::Trap) { record(Stop::Exit); break; }
            const bool call=step.kind==xref::Call, jump=step.kind==xref::Jump, cond=step.kind==xref::Conditional;
            if (call || jump || cond) {
                if (step.relative) {
                    const auto dest=std::int64_t(entry)+after+step.displacement;
                    if (dest<0 || dest>=image.pe.image_size) return false;
                    const auto target=static_cast<std::uint32_t>(dest);
                    if (dispatch && target>=entry && target<range->end) entries.set(target-entry);
                    if (!call && target>=entry && target<range->end) {
                        if (jump) { off=target-entry; continue; }
                        if (top==pending.size()) return false;
                        pending[top++]=target-entry;
                    } else {
                        const auto stop=at_transfer(entry+off,thunk_slot(target));
                        if (stop!=Stop::None || (!call && exit_block(target))) {
                            record(stop==Stop::None ? Stop::Exit : stop);
                            if (!cond) break;
                        } else if (!call) return false;
                        if (call && step.length==5 && code[off]==0xe8 && size-after<=8 &&
                            std::all_of(code.begin()+after,code.begin()+size,[](auto b){return b==0x90 || b==0xcc;})) {
                            if (next || !target || (target>entry && target<range->end)) return false;
                            next=target;
                            break;
                        }
                    }
                } else {
                    if (cond) return false;
                    const auto stop=at_transfer(entry+off,transfer_slot(entry+off,jump));
                    if (stop!=Stop::None) { record(stop); break; }
                    if (jump) {
                        if (!dispatch || dispatches>=4) return false;
                        // Use only already decoded, adjacent instructions.
                        // The local switch probe cannot call back into
                        // another function's return analysis.
                        const auto previous=[&](std::uint32_t ip) {
                            auto pos=ip-entry;
                            while (pos && ip-entry-pos<15 && occupied[pos-1]) {
                                if (starts[--pos]) return ip-entry-pos;
                            }
                            return 0u;
                        };
                        const auto table=switch_at(image,entry+off,entry,range->end,previous,SwitchView::Local);
                        if (!table || table->possible() || table->prefix || table->roots_only ||
                            !table->other_local.empty() || table->proof_start<entry ||
                            table->proof_start>=entry+off || table->targets.empty() ||
                            table->targets.size()>pending.size()-top) return false;
                        ++dispatches;
                        for (auto j=table->proof_start-entry+1;j<=off;++j) guards.set(j);
                        for (auto target:table->targets) {
                            if (target<entry || target>=range->end) return false;
                            entries.set(target-entry);
                            pending[top++]=target-entry;
                        }
                        break;
                    }
                }
            }
            off=after;
        }
    }
    // An edge discovered after dispatch can also bypass the guard.
    if (dispatch && dispatches && (entries&guards).any()) return false;
    if (cleanup) return !resumed && !next && effect!=Stop::None;
    // No stack coordinates cross a wrapper boundary. Validate the
    // standalone unwind record and the actual allocation even if the
    // compiler reports several home saves at the offset of the SUB.
    if ((nested || next) && (range->handler_data || range->entry!=entry || range->entry_end!=range->end))
        return false;
    if ((resumed || effect==Stop::Unwind || nested || next) && !throw_leaves_frame(image,entry,range->end))
        return false;
    return true;
}

NoReturnCalls::Stop NoReturnCalls::wrapper(std::uint32_t entry, unsigned depth) const {
    auto bytes=code_at(entry);
    bytes=bytes.first(std::min<std::size_t>(bytes.size(),512));
    if (!(entry>=text_rva && entry-text_rva<text.size()) && !image.contiguous_code(entry,bytes.size())) return Stop::None;
    // Ordinary returning functions usually end the probe in their first
    // basic block. Consult .pdata only when there is a possible exit to prove.
    bool checked=false;
    std::optional<std::pair<std::uint32_t,std::uint32_t>> range;
    auto fits=[&](std::uint32_t after) {
        if (!checked) { range=image.function_range(entry); checked=true; }
        return !range || (range->first==entry && after<=range->second);
    };
    // A throw stops this call, but an enclosing handler can return.
    // Carry its distinct effect through every wrapper in the chain.
    const auto closes=[&](Stop stop,std::uint32_t after) {
        if (!fits(after)) return Stop::None;
        if (stop==Stop::Unwind && (!range || !throw_leaves_frame(image,entry,range->second))) {
            // The straight-line prefix alone says nothing about exceptional
            // exits. A full graph proof can also account for cleanup pads.
            if (!range) return Stop::None;
            const auto owner=image.runtime_piece(entry);
            if (!owner || !owner->handler_data) return Stop::None;
            return closed_wrapper(entry);
        }
        return stop;
    };
    auto ip=entry;
    for (unsigned i=0; i<96 && !bytes.empty(); ++i) {
        const auto step=control_step(bytes,false,image.pe.subsystem);
        if (!step.length) return Stop::None;
        if (step.kind==xref::Trap) return closes(Stop::Exit,ip+step.length);
        if (step.kind==xref::Conditional) return closed_wrapper(entry);
        const bool jump=step.kind==xref::Jump, call=step.kind==xref::Call;
        const auto after=ip+step.length;
        bytes=bytes.subspan(step.length);
        if (call || jump) {
            if (!step.relative) {
                const auto stop=at_transfer(ip,transfer_slot(ip,jump));
                if (stop!=Stop::None) return closes(stop,after);
            } else {
                const auto dest=std::int64_t(after)+step.displacement;
                if (dest>=0 && dest<image.pe.image_size) {
                    const auto target=static_cast<std::uint32_t>(dest);
                    const auto stop=at_transfer(ip,thunk_slot(target));
                    if (stop!=Stop::None) return closes(stop,after);
                    bool tail=jump;
                    if (!tail && (bytes.empty() || bytes[0]==0x90 || bytes[0]==0xcc)) {
                        if (!fits(after)) return Stop::None;
                        if (range && range->second-after<=bytes.size() && range->second-after<=8) {
                            const auto padding=bytes.first(range->second-after);
                            tail=std::all_of(padding.begin(),padding.end(),[](auto b){return b==0x90 || b==0xcc;});
                        }
                    }
                    if (tail && depth && target!=entry) {
                        const auto child=wrapper(target,depth-1);
                        // A bare incremental-link jump creates no stack
                        // frame. It cannot intercept a callee's unwind.
                        // In particular, a preceding prologue or a handler
                        // on this entry must still go through closes().
                        if (child==Stop::Unwind && jump && ip==entry &&
                            image.incremental_target(entry)==target) return child;
                        if (child!=Stop::None) return closes(child,after);
                    }
                }
            }
            if (jump) return Stop::None;
        }
        ip=after;
    }
    return Stop::None;
}

namespace {
// A byte pattern only selects a candidate. The decoded walk below must
// reach UD2 on every path, including the instruction after each INT3.
bool trap_candidate(std::span<const std::uint8_t> code) {
    const auto *p=code.data();
    for (unsigned opcode:{0x0bu,0xe8u}) {
        unsigned off=opcode==0x0b ? 1 : 0;
        const auto end=opcode==0x0b ? code.size() : code.size()>5 ? code.size()-5 : 0;
        while (off<end) {
            const auto *q=static_cast<const std::uint8_t *>(std::memchr(p+off,opcode,end-off));
            if (!q) break;
            if (opcode==0x0b ? q[-1]==0x0f : q[5]==0xcc) return true;
            off=static_cast<unsigned>(q-p)+1;
        }
    }
    return false;
}

bool trap_chain(const Image &image,std::uint32_t entry) {
    std::array<std::uint32_t,3> chain;
    for (unsigned level=0;level<chain.size();++level) {
        chain[level]=entry;
        const auto row=image.runtime_piece(entry);
        if (!row || row->entry!=entry || row->begin!=entry || row->entry_end!=row->end ||
            row->handler_data || row->end-entry>wrapper_extent) return false;
        const auto size=row->end-entry;
        const auto bytes=image.at(entry,true);
        if (bytes.size()<size) return false;
        const auto code=bytes.first(size);
        const auto n=trap_tail(code);
        if (!n) return false;
        const bool child=n>=5 && n<size && code[n-5]==0xe8 && code[n]==0xcc;
        const auto frame=image.fixed_stack_allocation(row->end-1);
        if (!frame || frame->begin!=entry || frame->end!=row->end ||
            !image.contiguous_code(entry,size)) return false;

        std::bitset<wrapper_extent> starts,occupied;
        std::array<unsigned,96> pending;
        unsigned top=1,fuel=96;
        pending[0]=0;
        std::optional<std::uint32_t> next;
        while (top) {
            auto off=pending[--top];
            for (;;) {
                if (off>=size) return false;
                if (starts[off]) break;
                if (!fuel--) return false;
                ZydisDecodedInstruction ins;
                if (!intel_decoder().read(code.subspan(off),ins,nullptr)) return false;
                const auto after=off+ins.length;
                starts.set(off);
                for (auto k=off;k<after;++k) {
                    if (occupied[k]) return false;
                    occupied.set(k);
                }
                if (ins.mnemonic==ZYDIS_MNEMONIC_UD2) break;
                const auto cat=ins.meta.category;
                if (cat==ZYDIS_CATEGORY_RET || cat==ZYDIS_CATEGORY_SYSRET || cat==ZYDIS_CATEGORY_SYSTEM ||
                    cat==ZYDIS_CATEGORY_SYSCALL || cat==ZYDIS_CATEGORY_UINTR || cat==ZYDIS_CATEGORY_VTX ||
                    (cat==ZYDIS_CATEGORY_INTERRUPT && ins.mnemonic!=ZYDIS_MNEMONIC_INT3) ||
                    undefined_opcode(ins.mnemonic) || ins.mnemonic==ZYDIS_MNEMONIC_HLT ||
                    ins.meta.branch_type==ZYDIS_BRANCH_TYPE_FAR) return false;
                if (cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR) {
                    if (!ins.raw.imm[0].is_relative) return false;
                    const auto dest=std::int64_t(after)+ins.raw.imm[0].value.s;
                    if (dest<after || dest>=size) return false;
                    if (cat==ZYDIS_CATEGORY_UNCOND_BR) { off=static_cast<unsigned>(dest); continue; }
                    if (top==pending.size()) return false;
                    pending[top++]=static_cast<unsigned>(dest);
                }
                // Ordinary calls, including opaque callbacks, can return.
                // Only a final direct CALL can delegate the remaining proof.
                if (cat==ZYDIS_CATEGORY_CALL && ins.raw.imm[0].is_relative) {
                    const auto dest=std::int64_t(entry)+after+ins.raw.imm[0].value.s;
                    if (dest<0 || dest>=image.pe.image_size || (dest>=entry && dest<row->end) ||
                        image.at(static_cast<std::uint32_t>(dest),true).empty()) return false;
                    if (child && after==n && ins.length==5) {
                        next=static_cast<std::uint32_t>(dest);
                        if (std::find(chain.begin(),chain.begin()+level+1,*next)!=chain.begin()+level+1) return false;
                        break;
                    }
                }
                off=after;
            }
        }
        if (!next) return true;
        entry=*next;
    }
    return false;
}
} // namespace

bool NoReturnCalls::prove(std::uint32_t target) const {
    if (target>=image.pe.image_size) return false;
    if (!slots->empty() && thunk(target)!=Stop::None) return true;
    const auto bytes=code_at(target);
    const auto code=bytes.first(std::min<std::size_t>(bytes.size(),wrapper_extent));
    if ((!slots->empty() || has_fastfail_bytes(code)) && wrapper(target,3)!=Stop::None) return true;
    if (!windows_user_subsystem(image.pe.subsystem)) return false;
    if (!slots->exits.empty() && !pages.empty() && !(target&15)) {
        const auto &page=pages[target>>16];
        if (!page || !page->possible_branching[(target&65535)>>4]) return false;
    } else if (!trap_candidate(code)) return false;
    return trap_chain(image,target);
}

bool NoReturnCalls::cached(std::uint8_t &states, unsigned shift, std::uint32_t target) const {
    const auto prior = (states >> shift) & 3u;
    if (prior) return prior == 2;
    const bool result = prove(target);
    states |= static_cast<std::uint8_t>((1 + unsigned(result)) << shift);
    return result;
}

bool NoReturnCalls::ends_cold_arm(std::uint32_t ip,std::uint32_t direct) {
    if (stops(ip,direct)) return true;
    // A split cold arm can share an FDE with unrelated code. For the
    // re-entry check, an entirely closed local graph proves
    // that the arm cannot rejoin. A dynamic import alone cannot do this.
    if (!image.is_elf() || ip<elf_caller.first || ip>=elf_caller.second) return false;
    if (!slots) slots=&image.nonreturning_imports();
    return elf_end(direct)==ElfEnd::Closed && plain_elf_frame(image,elf_caller.first,elf_caller.second).has_value();
}

// A process exit can also end a block in a cluster of different
// exit paths. A wrapper needs the same verified termination slot at
// the caller's independently decoded frame end. A name is insufficient.
bool NoReturnCalls::elf_exit_site(std::uint32_t ip,std::optional<std::uint32_t> direct,
                                  unsigned length,const FlowInstruction *peer) {
    const auto code=code_at(ip);
    if (code.size()<length || !image.loader_unchanged(ip,length)) return false;
    if (direct) {
        if (length!=5 || code[0]!=0xe8 ||
            std::int64_t(ip)+5+xref::detail::signed32(code.data()+1)!=*direct) return false;
    } else if (length!=6 || code[0]!=0xff || code[1]!=0x15) return false;
    const auto slot=elf_slot(ip,direct);
    if (!slots) slots=&image.nonreturning_imports();
    if (slot>=0) return classify(slot)==Stop::Exit;
    if (!direct || !peer || peer->ip<=ip || peer->length!=5 || peer->target==UINT32_MAX ||
        !peer->no_return || peer->flow!=Flow::Call || !elf_exit_site(peer->ip,peer->target,peer->length)) return false;
    const auto caller=image.function_range(ip);
    if (!caller || caller->second-peer->ip!=peer->length || !plain_elf_frame(image,caller->first,caller->second))
        return false;
    if (elf_caller!=*caller) {
        elf_caller=*caller;
        elf_pads_known=false;
    }
    return elf_wrapper(*direct,elf_slot(peer->ip,peer->target));
}

bool NoReturnCalls::stops(std::uint32_t ip, std::optional<std::uint32_t> direct) {
    if (image.is_elf()) {
        // Accept a versioned transfer at an exact frame end or when
        // its only putative fall-through is an independently described
        // landing pad. An ordinary in-body continuation stays intact.
        if (ip<elf_caller.first || ip>=elf_caller.second) {
            const auto fn=image.function_range(ip);
            if (!fn) return false;
            elf_caller=*fn;
            elf_pads_known=false;
        }
        if (!elf_pads_known) {
            elf_pads_known=true;
            elf_pads.clear();
            if (elf_eh_frame(image,elf_caller.first,elf_caller.second)) {
                const auto paths=elf_exception_paths(image,elf_caller.first,elf_caller.second);
                if (paths.gnu_roots && paths.format.find("unverified")==std::string::npos) {
                    for (const auto &path:paths.paths) elf_pads.push_back(path.entry);
                    std::sort(elf_pads.begin(),elf_pads.end());
                    elf_pads.erase(std::unique(elf_pads.begin(),elf_pads.end()),elf_pads.end());
                }
            }
        }
        if (elf_caller.second-ip>15 && elf_pads.empty()) return false;
        ZydisDecodedInstruction ins;
        if (!intel_decoder().read(code_at(ip),ins,nullptr) || ins.mnemonic!=ZYDIS_MNEMONIC_CALL ||
            ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_width!=64 ||
            elf_caller.second-ip<ins.length || (direct && (!ins.raw.imm[0].is_relative ||
                std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s!=*direct))) return false;
        const bool boundary=elf_caller.second-ip==ins.length ||
            std::binary_search(elf_pads.begin(),elf_pads.end(),ip+ins.length);
        if (!boundary && elf_pads.empty()) return false;
        const auto slot=elf_slot(ip,direct);
        if (slot<0 && !direct) return false;
        if (!slots) slots=&image.nonreturning_imports();
        if (slot>=0) {
            auto effect=classify(slot);
            if (effect==Stop::None) {
                const auto *def=elf_definition(slot);
                if (def && (boundary || def->unwind) && elf_end(def->begin)!=ElfEnd::Unknown)
                    effect=def->unwind ? Stop::Unwind : Stop::Exit;
            }
            // A named runtime throw in a verified LSDA frame can be
            // followed by another cold arm. Preserve its exceptional
            // edge, but never flow into that unrelated handler.
            return boundary ? effect!=Stop::None : effect==Stop::Unwind;
        }
        return boundary && direct && (elf_wrapper(*direct) || elf_end(*direct)!=ElfEnd::Unknown);
    }
    if (!slots) slots=&image.nonreturning_imports();
    if (slots->empty() && (!direct || !windows_user_subsystem(image.pe.subsystem))) return false;
    if (!direct) return at_transfer(ip,transfer_slot(ip,false))!=Stop::None;
    // The same import thunk may receive different flags at two sites.
    // A site-dependent raise must not populate a target-only cache.
    if (!slots->raises.empty() && raise_slot(thunk_slot(*direct))) return noncontinuable(ip);
    if (!pages.empty() && *direct < image.pe.image_size) {
        if ((*direct & 15) == 0) {
            auto &page = pages[*direct >> 16];
            if (!page) page = std::make_unique<Page>();
            return cached(page->results[(*direct & 65535) >> 6], (*direct >> 3) & 6, *direct);
        }
        if (unaligned_pages.empty())
            unaligned_pages.resize((std::uint64_t(image.pe.image_size) + 4095) / 4096);
        auto &page = unaligned_pages[*direct >> 12];
        if (!page && unaligned_count < (32u << 10)) {
            page = std::make_unique<TargetPage>();
            ++unaligned_count;
        }
        if (page) return cached((*page)[(*direct & 4095) >> 2], (*direct & 3) * 2, *direct);
    }
    // Whole-image workers may have exhausted their sparse page limit.
    // Do not share results obtained under a different branch filter.
    if (!pages.empty()) return prove(*direct);
    auto &cache=slots->proof(*direct);
    const auto value=cache.load(std::memory_order_relaxed);
    if (value && (value>>8)==*direct) return (value&255)==2;
    const bool result=prove(*direct);
    cache.store((std::uint64_t(*direct)<<8)|(1u+unsigned(result)),std::memory_order_relaxed);
    return result;
}

namespace {
// A callee proof applies to the call, not to code that happens to follow
// it. Cut the candidate fall-throughs together and demand independent
// reachability from the real entry. A self-loop or a cycle between
// continuations cannot justify its own inputs.
struct ExitSite {
    unsigned index,join;
};

template<class Code>
void refine_exit_joins(const Image &image,std::uint32_t entry,Code &code,bool bounded,bool discovered) {
    if (!image.is_elf() || code.ops.size()<2 || code.ops.size()>12288) return;
    // Only selector uncertainty may be retried. Prefixes, guessed targets,
    // secondary roots and unrelated gaps cannot witness an exit.
    const bool trial=discovered && bounded && !code.partial.empty() && code.jumps.empty() &&
        !code.switches.empty() && std::ranges::all_of(code.switches,[](const auto &row) {
            const auto &t=row.second;
            return !t.prefix && !t.roots_only && t.other_local.empty() && !t.targets.empty() &&
                (!t.possible() || t.loop);
        });
    const bool complete=bounded && (trial || code.partial.empty());
    constexpr auto listing=std::is_same_v<Code,FlowListing>;
    const auto item=[&](const auto &it) {
        if constexpr (listing) return *it;
        else return it->second.as_flow(it->first,image.pe.subsystem);
    };
    const auto incoming=[&](const auto &it) {
        if constexpr (listing) return std::ranges::binary_search(code.labels,it->ip);
        else return it->second.incoming;
    };
    const auto nop=[&](const auto &it) {
        if constexpr (!listing) return it->second.ins.mnemonic==ZYDIS_MNEMONIC_NOP;
        else {
            ZydisDecodedInstruction ins;
            return intel_decoder().read(image.at(it->ip,true),ins,nullptr) &&
                   ins.length==it->length && ins.mnemonic==ZYDIS_MNEMONIC_NOP;
        }
    };
    // A possible table with an open local domain supplies no proof of
    // reachability. Do not count a guessed continuation as a live arm.
    const auto open=!trial && std::ranges::any_of(code.switches,[](const auto &item) {
        return item.second.possible() && !item.second.checked_local_domain();
    });
    const bool local=!open && (trial || code.partial.empty() || code.switch_limited);
    std::array<std::vector<ExitSite>,5> levels;
    enum : unsigned { Local, Repeated, Imported, Padded, Direct };
    const auto tail=item(code.ops.rbegin());
    const bool same_tail=complete && code.switches.empty() && code.jumps.empty() &&
                          tail.no_return && tail.flow==Flow::Call && tail.length==5;
    NoReturnCalls calls(image);
    std::optional<std::uint32_t> exact_end;
    const auto frame_end=[&]() {
        if (exact_end) return *exact_end;
        exact_end=0;
        const auto fn=image.function_range(entry);
        if (!fn || fn->first!=entry || fn->second<=entry ||
            !image.readonly_section(entry,fn->second-entry,true)) return 0u;
        if (!plain_elf_frame(image,entry,fn->second)) {
            if (!elf_eh_frame(image,entry,fn->second) || !plain_elf_frame(image,entry,fn->second,true))
                return 0u;
            // Accept an exact language frame only with validated EH
            // metadata. Keep all exceptional exits. No landing pad by
            // itself can prove the normal successor below.
            const auto paths=elf_exception_paths(image,entry,fn->second);
            if (!paths.gnu_roots || paths.split_incomplete ||
                paths.format.find("unverified")!=std::string::npos) return 0u;
        }
        exact_end=fn->second;
        return *exact_end;
    };
    unsigned local_budget=256,index=0;
    for (auto it=code.ops.begin();it!=code.ops.end();++it,++index) {
        const auto call=item(it);
        if (call.flow!=Flow::Call || call.no_return || (call.length!=5 && call.length!=6)) continue;
        auto dest=std::next(it);
        auto address=std::uint64_t(call.ip)+call.length;
        unsigned join=index+1;
        while (dest!=code.ops.end() && item(dest).ip==address && !incoming(dest) &&
               bounded && item(dest).flow==Flow::Next && nop(dest)) {
            address+=item(dest).length;
            ++dest;
            ++join;
        }
        if (dest==code.ops.end() || address==entry || item(dest).ip!=address || !incoming(dest)) continue;
        const bool direct=call.target!=UINT32_MAX;
        const bool gap=join!=index+1;
        if (local && !gap && direct && call.length==5 && local_budget) {
            --local_budget;
            if (calls.ends_cold_arm(call.ip,call.target)) {
                levels[Local].push_back({index,join});
                continue;
            }
        }
        if (!bounded || call.ip<entry || !calls.elf_exit_site(call.ip,
                direct ? std::optional{call.target} : std::nullopt,call.length,
                complete && !open ? &tail : nullptr) || address>=frame_end()) continue;
        if (gap && !image.loader_unchanged(call.ip,static_cast<unsigned>(address-call.ip))) continue;
        const bool corroborated=same_tail && direct && call.target==tail.target && tail.ip>call.ip &&
                                *exact_end-tail.ip==tail.length;
        const auto proof=(!complete || open) ? Direct : gap ? Padded : corroborated ? Repeated : Imported;
        levels[proof].push_back({index,join});
    }
    if (std::ranges::all_of(levels,[](const auto &v){return v.empty();})) return;

    // The listing adapter borrows the current ops. Do not write a
    // no_return bit until the last consumer of this snapshot has gone.
    std::vector<unsigned> accepted;
    std::vector<std::uint32_t> sites;
    {
        const CFGPartition partition{entry,{},true};
        const auto cfg=[&]() -> FunctionCFG {
            if constexpr (listing) return FunctionCFG(code,{},std::nullopt,{},partition);
            else return FunctionCFG(code,image.pe.subsystem,{},partition);
        }();
        const auto root=cfg.block_at(entry);
        if (root==FunctionCFG::absent) return;
        std::vector<std::uint8_t> cuts(cfg.blocks.size());
        for (unsigned level=Local;level<Direct;++level) {
            const auto &group=levels[level];
            if (group.empty()) continue;
            // Local and same-target proofs survive a failed later group.
            for (auto site:group) cuts[cfg.owner[site.index]]=1;
            CFGOrder normal;
            bool covers=normal.prepare(cfg,root,cuts);
            if (!covers && level==Padded) {
                // A cut can detach a run of alignment NOPs. These are
                // retained in raw assembly, but cannot witness a join.
                std::vector<bool> covered(cfg.blocks.size());
                for (auto id:normal.schedule) covered[id]=true;
                for (auto site:group)
                    for (unsigned i=site.index+1;i<site.join;++i) {
                        const auto block=cfg.owner[i];
                        if (cfg.blocks[block].last<site.join) covered[block]=true;
                    }
                covers=std::ranges::all_of(covered,[](bool ok){return ok;});
            }
            for (auto site:group) {
                if (covers) accepted.push_back(site.index);
                else cuts[cfg.owner[site.index]]=0;
            }
        }
        // On an unfinished graph we only certify a local pair of
        // witnesses. Prove both the transfer and its continuation from
        // entry without any indirect jump or candidate fall-through.
        // Further unknown edges can add paths, not invalidate these.
        // The listing's partial reason is deliberately left intact.
        if (!levels[Direct].empty()) {
            for (unsigned id=0;id<cfg.blocks.size();++id)
                if (cfg.instructions[cfg.blocks[id].last].flow==Flow::IndirectJump) cuts[id]=1;
            for (auto site:levels[Direct]) cuts[cfg.owner[site.index]]=1;
            CFGOrder direct;
            direct.prepare(cfg,root,cuts);
            std::vector<bool> live(cfg.blocks.size());
            for (auto id:direct.schedule) live[id]=true;
            for (auto site:levels[Direct]) {
                const auto call=cfg.owner[site.index],join=cfg.owner[site.join];
                if (live[call] && live[join] && cfg.blocks[join].first==site.join)
                    accepted.push_back(site.index);
            }
        }
        if (trial) {
            sites.reserve(accepted.size());
            for (auto at:accepted) sites.push_back(cfg.instructions[at].ip);
        }
    }
    if (trial) {
        // All continuations still need independent predecessors. Recheck
        // every table read on exactly this set of cuts before publishing
        // either result. On failure use the ordinary partial-graph rules.
        std::ranges::sort(sites);
        std::string partial;
        if (!sites.empty()) switch_coverage(image,code.switches,partial,entry,tail.ip,sites);
        if (sites.empty() || !partial.empty())
            return refine_exit_joins(image,entry,code,bounded,false);
        code.switch_limited=false;
        code.partial.clear();
    }
    if constexpr (listing) {
        for (auto at:accepted) code.ops[at].no_return=true;
    } else if (!accepted.empty()) {
        std::ranges::sort(accepted);
        auto it=code.ops.begin();
        unsigned current=0;
        for (auto at:accepted) {
            std::advance(it,at-current);
            it->second.no_return=true;
            current=at;
        }
    }
}
}

void mark_closed_joins(const Image &image,std::uint32_t entry,FlowListing &code,bool discovered) {
    if (code.labels.size()<2 || code.overlapping || code.resume) return;
    refine_exit_joins(image,entry,code,true,discovered);
}

void mark_closed_joins(const Image &image,std::uint32_t entry,FunctionCode &code,bool discovered) {
    if (!code.has_targets || code.overlap || code.resume_rva || code.fragment) return;
    refine_exit_joins(image,entry,code,!code.inferred && !code.windowed,discovered);
}
} // namespace dfa::native
