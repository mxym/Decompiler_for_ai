#include "native_noreturn.hpp"
#include "native_decode.hpp"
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
        // A final direct CALL followed by alignment NOPs can lead into
        // a group of helpers. This is only a filter for the full walk.
        if (n>=5 && n<code.size() && code.size()-n<=8 && code[n-5]==0xe8 && code[n]==0x90) return true;
        if (n>=2 && code[n-2]==0xcd && code[n-1]==0x29 && windows_user_subsystem(image.pe.subsystem)) return true;
        const auto after=std::int64_t(entry)+static_cast<std::int64_t>(n);
        auto closes=[&](std::int32_t disp,bool jump) {
            const auto dest=after+disp;
            return dest>=0 && dest<image.pe.image_size && ((jump && dest>=entry && std::size_t(dest-entry)<code.size()) ||
                thunk(static_cast<std::uint32_t>(dest))==Stop::Exit);
        };
        if (n>=2 && code[n-2]==0xeb && closes(static_cast<std::int8_t>(code[n-1]),true)) return true;
        if (n>=5 && (code[n-5]==0xe8 || code[n-5]==0xe9) &&
            closes(xref::detail::signed32(code.data()+n-4),code[n-5]==0xe9)) return true;
        if (n>=6 && code[n-6]==0xff && (code[n-5]==0x15 || code[n-5]==0x25)) {
            const auto slot=after+xref::detail::signed32(code.data()+n-4);
            if (classify(slot)==Stop::Exit) return true;
        }
        if (code[n-1]!=0x90 && code[n-1]!=0xcc) break;
    }
    return false;
}

NoReturnCalls::NoReturnCalls(const Image &input,bool whole_image) : image(input) {
    if (!whole_image) return;
    slots=&image.nonreturning_imports();
    if (image.is_elf() || (slots->empty() && !windows_user_subsystem(image.pe.subsystem))) return;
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
    auto rows=image.at(image.pe.exception.rva);
    rows=rows.first(std::min<std::size_t>(image.pe.exception.size,rows.size()));
    std::span<const std::uint8_t> code;
    std::uint32_t base=0;
    for (;rows.size()>=12;rows=rows.subspan(12)) {
        std::uint32_t start,end;
        std::memcpy(&start,rows.data(),4);
        std::memcpy(&end,rows.data()+4,4);
        if ((start&15) || end<=start || end>image.pe.image_size || end-start>wrapper_extent) continue;
        if (start<base || end-base>code.size()) {
            base=start;
            code=image.at(start,true);
            for (const auto &s : image.pe.sections)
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
bool NoReturnCalls::elf_wrapper(std::uint32_t entry) const {
    if (slots->exits.empty()) return false;
    const auto range=image.function_range(entry);
    if (!range || range->first!=entry || range->second-entry>128 ||
        (entry<elf_caller.second && elf_caller.first<range->second)) return false;
    auto bytes=code_at(entry);
    if (bytes.size()<range->second-entry) return false;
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
            if (bytes.empty()) return classify(slot)==Stop::Exit;
            if (caught || !slots->begin_catch || *slots->begin_catch!=slot) return false;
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

NoReturnCalls::Stop NoReturnCalls::thunk(std::uint32_t target) const {
    for (unsigned i=0;i<5;++i) {
        const auto bytes=code_at(target);
        if (bytes.empty()) return Stop::None;
        if (bytes[0]==0xff || (bytes.size()>=2 && (bytes[0]&0xf0)==0x40 && bytes[1]==0xff))
            return through_slot(target,true);
        if (bytes.size()>=4 && std::memcmp(bytes.data(),"\xf3\x0f\x1e\xfa",4)==0) { target+=4; continue; }
        if (bytes[0]!=0xeb && bytes[0]!=0xe9) return Stop::None;
        const unsigned length=bytes[0]==0xeb ? 2 : 5;
        if (bytes.size()<length) return Stop::None;
        const auto disp=length==2 ? static_cast<std::int8_t>(bytes[1]) : xref::detail::signed32(bytes.data()+1);
        const auto next=std::int64_t(target)+length+disp;
        if (next<0 || next>=image.pe.image_size) return Stop::None;
        target=static_cast<std::uint32_t>(next);
    }
    return Stop::None;
}

// A branching wrapper may converge on an exit or a closed loop. Follow both
// successors. Ordinary calls may return. Any reachable RET, unknown tail,
// overlap, undecodable instruction or fall-through out of the range defeats
// the proof. The cheap tail check only selects candidates for this extra walk.
bool NoReturnCalls::closed_wrapper(std::uint32_t entry) const {
    if (!slots->exits.empty() && !pages.empty() && !(entry&15)) {
        const auto &page=pages[entry>>16];
        if (!page || !page->possible_branching[(entry&65535)>>4]) return false;
    }
    // Each body can have at most one pending final call. A back edge
    // closes the group only after *all* local successors in every member
    // have been checked. At least one real terminal path must exist.
    std::array<std::uint32_t,4> chain;
    bool exits=false;
    for (unsigned i=0;i<chain.size();++i) {
        chain[i]=entry;
        std::optional<std::uint32_t> next;
        if (!closed_member(entry,i!=0,next,exits)) return false;
        if (!next) return !i || exits;
        for (unsigned j=0;j<=i;++j) if (chain[j]==*next) return exits;
        entry=*next;
    }
    return false;
}

bool NoReturnCalls::closed_member(std::uint32_t entry,bool nested,
                                  std::optional<std::uint32_t> &next,bool &exits) const {
    const auto range=image.runtime_piece(entry);
    if (!range || range->begin!=entry || range->end-entry>wrapper_extent) return false;
    const auto size=range->end-entry;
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
    std::bitset<wrapper_extent> starts, occupied;
    std::array<unsigned,96> pending;
    unsigned top=1, fuel=96;
    pending[0]=0;
    while (top) {
        auto off=pending[--top];
        for (;;) {
            if (off>=size) return false;
            if (starts[off]) break;
            if (!fuel || occupied[off]) return false;
            --fuel;
            const auto step=control_step(code.subspan(off),true,image.pe.subsystem);
            if (!step.length || step.length>size-off) return false;
            starts.set(off);
            for (unsigned i=0;i<step.length;++i) {
                if (occupied[off+i]) return false;
                occupied.set(off+i);
            }
            const auto after=off+step.length;
            if (step.kind==xref::Trap) { exits=true; break; }
            const bool call=step.kind==xref::Call, jump=step.kind==xref::Jump, cond=step.kind==xref::Conditional;
            if (call || jump || cond) {
                if (step.relative) {
                    const auto dest=std::int64_t(entry)+after+step.displacement;
                    if (dest<0 || dest>=image.pe.image_size) return false;
                    const auto target=static_cast<std::uint32_t>(dest);
                    if (!call && target>=entry && target<range->end) {
                        if (jump) { off=target-entry; continue; }
                        if (top==pending.size()) return false;
                        pending[top++]=target-entry;
                    } else {
                        const auto stop=thunk(target);
                        if (stop==Stop::Unwind) return false;
                        if (stop==Stop::Exit || (!call && exit_block(target))) {
                            exits=true;
                            if (!cond) break;
                        } else if (!call) return false;
                        if (call && step.length==5 && code[off]==0xe8 && size>after && size-after<=8 &&
                            std::all_of(code.begin()+after,code.begin()+size,[](auto b){return b==0x90;})) {
                            if (next || !target || (target>entry && target<range->end)) return false;
                            next=target;
                            break;
                        }
                    }
                } else {
                    if (cond) return false;
                    const auto stop=through_slot(entry+off,jump);
                    if (stop==Stop::Unwind) return false;
                    if (stop==Stop::Exit) { exits=true; break; }
                    if (jump) return false;
                }
            }
            off=after;
        }
    }
    if (nested || next) {
        // Never carry a proof across a possible local catch, a chained
        // unwind row, an inferred boundary or inconsistent stack data.
        if (range->handler_data || range->entry!=entry || range->entry_end!=range->end) return false;
        const auto frame=image.fixed_stack_allocation(range->end-1);
        if (!frame || frame->begin!=entry || frame->end!=range->end) return false;
    }
    return true;
}

bool NoReturnCalls::wrapper(std::uint32_t entry, unsigned depth) const {
    auto bytes=code_at(entry);
    bytes=bytes.first(std::min<std::size_t>(bytes.size(),512));
    if (!(entry>=text_rva && entry-text_rva<text.size()) && !image.contiguous_code(entry,bytes.size())) return false;
    // Ordinary returning functions usually end the probe in their first
    // basic block. Consult .pdata only when there is a possible exit to prove.
    bool checked=false;
    std::optional<std::pair<std::uint32_t,std::uint32_t>> range;
    auto fits=[&](std::uint32_t after) {
        if (!checked) { range=image.function_range(entry); checked=true; }
        return !range || (range->first==entry && after<=range->second);
    };
    auto ip=entry;
    for (unsigned i=0; i<96 && !bytes.empty(); ++i) {
        const auto step=control_step(bytes,false,image.pe.subsystem);
        if (!step.length) return false;
        if (step.kind==xref::Trap) return fits(ip+step.length);
        if (step.kind==xref::Conditional) return closed_wrapper(entry);
        const bool jump=step.kind==xref::Jump, call=step.kind==xref::Call;
        const auto after=ip+step.length;
        bytes=bytes.subspan(step.length);
        if (call || jump) {
            if (!step.relative) {
                const auto stop=through_slot(ip,jump);
                if (stop!=Stop::None) return stop==Stop::Exit && fits(after);
            } else {
                const auto dest=std::int64_t(after)+step.displacement;
                if (dest>=0 && dest<image.pe.image_size) {
                    const auto target=static_cast<std::uint32_t>(dest);
                    const auto stop=thunk(target);
                    if (stop!=Stop::None) return stop==Stop::Exit && fits(after);
                    bool tail=jump;
                    if (!tail && (bytes.empty() || bytes[0]==0x90 || bytes[0]==0xcc)) {
                        if (!fits(after)) return false;
                        if (range && range->second-after<=bytes.size() && range->second-after<=8) {
                            const auto padding=bytes.first(range->second-after);
                            tail=std::all_of(padding.begin(),padding.end(),[](auto b){return b==0x90 || b==0xcc;});
                        }
                    }
                    if (tail && depth && target!=entry && wrapper(target,depth-1)) return fits(after);
                }
            }
            if (jump) return false;
        }
        ip=after;
    }
    return false;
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
    if ((!slots->exits.empty() || has_fastfail_bytes(code)) && wrapper(target,3)) return true;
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

bool NoReturnCalls::stops(std::uint32_t ip, std::optional<std::uint32_t> direct) {
    if (image.is_elf()) {
        if (slots && slots->empty()) return false;
        // A versioned ELF binding is still dynamically resolved. Use it
        // only at the exact end of a known function. Never remove a
        // possible in-body continuation. Cache the range for nearby calls.
        if (ip<elf_caller.first || ip>=elf_caller.second) {
            const auto fn=image.function_range(ip);
            if (!fn) return false;
            elf_caller=*fn;
        }
        if (elf_caller.second-ip>15) return false;
        ZydisDecodedInstruction ins;
        if (!intel_decoder().read(code_at(ip),ins,nullptr) || ins.mnemonic!=ZYDIS_MNEMONIC_CALL ||
            ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_width!=64 ||
            elf_caller.second-ip!=ins.length || (direct && (!ins.raw.imm[0].is_relative ||
                std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s!=*direct))) return false;
        // Most calls have a local continuation. Only a verified last
        // instruction can require a scan of the dynamic relocations.
        const auto slot=elf_slot(ip,direct);
        if (slot<0 && !direct) return false;
        if (!slots) slots=&image.nonreturning_imports();
        if (slot>=0) return classify(slot)!=Stop::None;
        return direct && elf_wrapper(*direct);
    }
    if (!slots) slots=&image.nonreturning_imports();
    if (slots->empty() && (!direct || !windows_user_subsystem(image.pe.subsystem))) return false;
    if (!direct) return through_slot(ip,false)!=Stop::None;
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
    const auto key=(*direct ^ (*direct >> 12))*2654435761u;
    auto &saved=recent[key>>24];
    if (saved.target!=*direct) saved={*direct,prove(*direct)};
    return saved.stops;
}
} // namespace dfa::native
