#include "native_function.hpp"
#include "discovery/layout_evidence.hpp"
#include "discovery/shape_evidence.hpp"
#include "cfg/transfer_coverage.hpp"
#include "display/body_notes.hpp"
#include "display/call_annotation.hpp"
#include "display/native_display.hpp"
#include "display/atomic_statement.hpp"
#include "display/vector_display.hpp"
#include "ir/value_runs.hpp"
#include "ir/program_slice.hpp"
#include "ir/move_groups.hpp"
#include "metadata/language_metadata.hpp"
#include "display/compiler_noise.hpp"
#include "native_cppname.hpp"
#include "native_integer_select.hpp"
#include "native_compact_rows.hpp"
#include "native_conditions.hpp"
#include "native_sources.hpp"
#include "native_apx.hpp"
#include "native_field_listing.hpp"
#include "native_exception.hpp"
#include "native_function_cfg.hpp"
#include "native_entry_reads.hpp"
#include "native_stored_bytes.hpp"
#include "native_choices.hpp"
#include "native_call.hpp"
#include "native_callsite.hpp"
#include "native_sysv.hpp"
#include "native_call_inputs.hpp"
#include "native_winapi.hpp"
#include "native_decode.hpp"
#include "native_integer.hpp"
#include "native_noreturn.hpp"
#include "native_rich_cycle.hpp"
#include "native_leaf_slots.hpp"
#include "native_lane_fold.hpp"
#include "native_use.hpp"
#include "native_xref_decode.hpp"
#include "native_xmm.hpp"
#include <algorithm>
#include <array>
#include <charconv>
#include <iterator>
#include <tuple>

namespace dfa::native {
std::string hex_rva(std::uint64_t value) {
    char buf[16];
    auto end = std::to_chars(buf, buf + sizeof(buf), value, 16);
    return {buf, end.ptr};
}

namespace {
bool terminal(const FunctionOp &op) {
    const auto cat = op.ins.meta.category;
    return op.no_return || cat == ZYDIS_CATEGORY_RET || cat == ZYDIS_CATEGORY_UNCOND_BR || cat == ZYDIS_CATEGORY_SYSRET ||
           op.ins.mnemonic == ZYDIS_MNEMONIC_INT3 || undefined_opcode(op.ins.mnemonic) || op.ins.mnemonic == ZYDIS_MNEMONIC_HLT;
}

// A resolved indirect call can enter a block already decoded on another
// path. Count the same physical entry in fresh and replayed bodies, but
// do not treat such a call as a jump or an ordinary fall-through edge.
void local_call_entries(FunctionCode &code,std::span<const std::uint32_t> entries) {
    for (const auto target:entries) {
        const auto it=code.ops.find(target);
        if (it==code.ops.end()) continue;
        code.has_targets=true;
        ++it->second.incoming;
        it->second.non_branch_entry=true;
        it->second.indirect_entry=true;
        note_switch_entry(code.switches,target,true);
    }
}

// A boundary or interrupt ends a path. An unknown jump can also
// introduce local predecessors. A budget stop can be retried.
enum class WalkEnd { Complete, Stopped, Incomplete, Budget };
WalkEnd discover(const Image &image, std::uint32_t start, std::optional<std::uint32_t> end, bool operands,
              FunctionCode &code, bool recover_switches = true, unsigned budget=4096,unsigned split_budget=0,
              TransferView view=TransferView::Full,CFGProtectedCalls *pads=nullptr,
                 std::vector<std::uint32_t> *overlaps=nullptr,const FlowListing *parent=nullptr,bool leaf_only=false) {
    code.bound = end;
    code.inferred = !end.has_value();
    const auto region = image.at(start, true);
    const auto length = end ? std::min<std::size_t>(*end-start,region.size()) :
                              image.inferred_length(start,std::min<std::size_t>(region.size(),65536));
    const auto bound = std::uint64_t(start)+length;
    FunctionRegions regions{image,{start,static_cast<std::uint32_t>(bound)},end.has_value(),
                            code.fragment && !pads};
    // An overlapping executable section can change which bytes Image::at
    // selects. Ordinary functions stay in one contiguous file-backed span.
    const bool contiguous = image.contiguous_code(start, static_cast<std::size_t>(bound - start));
    const auto &decoder = intel_decoder();
    NoReturnCalls exit_calls(image);
    std::vector<std::uint32_t> pending;
    if (pads) pending=pads->roots;
    else pending.push_back(start);
    code.breakpoints=FunctionCode::Breakpoints::Unknown;
    auto status=WalkEnd::Complete;
    auto issue = [&](const char *reason,WalkEnd kind=WalkEnd::Incomplete) {
        if (kind==WalkEnd::Incomplete || status==WalkEnd::Complete) status=kind;
        note_incomplete(code.partial,reason);
    };
    using Iterator=decltype(code.ops)::iterator;
    std::vector<Iterator> deferred;
    std::vector<std::uint32_t> call_entries;
    bool indirect=false;
    std::size_t proof_work=0;
    SwitchFacts facts(SwitchFacts::Scope::Function);
    auto resolve_switch = [&](Iterator jump) {
        auto prev=jump;
        const auto span=regions.locate(jump->first);
        auto table=switch_at(image,jump->first,span.first,span.second,[&](auto ip) {
            return prev==code.ops.begin() ? 0u : ip-(--prev)->first;
        },SwitchView::Cases,&code.switches,span==regions.initial ? &facts : nullptr);
        if (!table) return false;
        if (!table->roots_only) facts.adding(*table);
        code.has_targets=true;
        table->each_transfer([&](auto target,unsigned){pending.push_back(target);});
        // Keep provisional roots out of the switch graph. They are
        // independent entries for data flow. The indirect transfer
        // retains its original conditional selector queries.
        if (table->roots_only) {
            auto &entries=call_entries;
            entries.insert(entries.end(),table->targets.begin(),table->targets.end());
        } else code.switches.emplace(jump->first,std::move(*table));
        return true;
    };
    while (!pending.empty()) {
        auto ip = pending.back();
        pending.pop_back();
        auto next = code.ops.lower_bound(ip);
        const auto span = regions.locate(ip,true);
        while (ip >= span.first && ip < span.second) {
            if (next != code.ops.end() && next->first == ip)
                break;
            // A catch can jump back into a large normal loop. Its verified
            // suffix was already walked, and has no cleanup-only rows.
            // An interior-byte collision still fails the overlap check.
            if (pads && pads->rejoined(ip)) break;
            if (next != code.ops.begin()) {
                const auto &prev = *std::prev(next);
                if (std::uint64_t(prev.first) + prev.second.ins.length > ip) {
                    if (overlaps) overlaps->insert(overlaps->end(),{prev.first,ip});
                    code.overlap = true;
                    issue("overlapping instruction streams");
                    break;
                }
            }
            // A recovered partition should not displace instructions that
            // already fit in the primary field analysis.
            if (split_budget && span!=regions.initial) {
                --split_budget;
                ++budget;
            }
            if (code.ops.size() >= budget) {
                if (!code.partial.empty())
                    code.partial += ", ";
                code.partial += std::to_string(budget)+"-instruction budget";
                code.resume_rva = ip;
                return WalkEnd::Budget;
            }
            const auto inserted = code.ops.try_emplace(next, ip);
            auto &op = inserted->second;
            const auto bytes = contiguous && span == regions.initial ? region.subspan(ip - start) : image.at(ip, true);
            const auto window=bytes.first(std::min<std::size_t>(bytes.size(), span.second - ip));
            if (!decoder.read(window, op.ins, operands ? op.ops : nullptr)) {
                code.ops.erase(inserted);
                if (decode_apx(window).length) {
                    code.apx=true;
                    issue("extended x64 operand analysis unavailable");
                } else issue("invalid or truncated instruction");
                break;
            }
            const auto after = std::uint64_t(ip) + op.ins.length;
            if (next != code.ops.end() && next->first < after) {
                if (overlaps) {
                    overlaps->push_back(ip);
                    for (auto it=next;it!=code.ops.end() && it->first<after;++it)
                        overlaps->push_back(it->first);
                }
                code.overlap = true;
                code.ops.erase(inserted);
                issue("overlapping instruction streams");
                break;
            }
            const auto cat = op.ins.meta.category;
            if (leaf_only && cat==ZYDIS_CATEGORY_CALL) return WalkEnd::Incomplete;
            if ((cat==ZYDIS_CATEGORY_CALL || cat==ZYDIS_CATEGORY_UNCOND_BR) && !op.ins.raw.imm[0].is_relative)
                indirect=true;
            const bool branch = cat == ZYDIS_CATEGORY_UNCOND_BR || cat == ZYDIS_CATEGORY_COND_BR;
            if ((branch || cat == ZYDIS_CATEGORY_CALL) && op.ins.raw.imm[0].is_relative) {
                const auto target = std::int64_t(after) + op.ins.raw.imm[0].value.s;
                if (target >= 0 && target < image.pe.image_size) {
                    op.direct = static_cast<std::uint32_t>(target);
                    if ((target >= span.first && target < span.second) || (branch && regions.locate(*op.direct,true).second)) {
                        code.has_targets = true;
                        if (branch && !(code.inferred && !code.fragment && ip == start && cat == ZYDIS_CATEGORY_UNCOND_BR))
                            pending.push_back(*op.direct);
                    }
                }
            } else if (cat == ZYDIS_CATEGORY_UNCOND_BR) {
                if (recover_switches && (op.ins.raw.modrm.mod==3 ||
                    (op.ins.raw.modrm.rm==4 && op.ins.raw.sib.scale==3) ||
                    (op.ins.operand_count_visible && op.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                     (frame_slot(op.ops[0],op.ins.address_width) ||
                      (op.ops[0].mem.index==ZYDIS_REGISTER_NONE &&
                       ZydisRegisterGetClass(op.ops[0].mem.base)==ZYDIS_REGCLASS_GPR64))))) {
                    if (!resolve_switch(inserted)) deferred.push_back(inserted);
                } else if (!recover_switches) issue("unresolved indirect jump");
            }
            if (cat == ZYDIS_CATEGORY_INTERRUPT) {
                op.no_return=windows_fastfail(op.ins,image.pe.subsystem);
                if (!op.no_return)
                    issue("interrupt transfer",terminal(op) ? WalkEnd::Stopped : WalkEnd::Incomplete);
            }
            if (cat==ZYDIS_CATEGORY_CALL) {
                op.no_return=exit_calls.stops(ip,op.direct);
                if (pads) {
                    if (auto pad=pads->activate(ip,after)) pending.push_back(pad);
                    if (pads->invalid) issue("partial protected call");
                }
            }
            if (terminal(op))
                break;
            if (after == span.second) {
                if (after < image.pe.image_size && regions.locate(static_cast<std::uint32_t>(after)).second) {
                    pending.push_back(static_cast<std::uint32_t>(after));
                    break;
                }
                if (regions.ends_at_entry()) {
                    issue("fall-through reaches another function entry",WalkEnd::Stopped);
                    code.resume_rva=static_cast<std::uint32_t>(after);
                } else issue("extent ends at fall-through",WalkEnd::Stopped);
                break;
            }
            ip = static_cast<std::uint32_t>(after);
        }
        if (pending.empty() && !deferred.empty()) std::erase_if(deferred,resolve_switch);
        if (!pending.empty() || !indirect || !recover_switches || code.overlap) continue;
        if (proof_work>=32768) {
            issue("indirect control-flow work limit");
            break;
        }
        proof_work+=code.ops.size();
        std::vector<FlowInstruction> flow;
        flow.reserve(code.ops.size());
        for (const auto &[ip,op]:code.ops) flow.push_back(op.as_flow(ip,image.pe.subsystem));
        const auto summary=function_transfer_notes(image,regions,flow,code.switches,code.jumps,code.transfers,pending,
                                                    &code.byte_tables,nullptr,&call_entries,view,parent);
        if (!pending.empty()) code.has_targets=true;
        else if (!summary.complete) {
            issue("unresolved indirect jump");
            if (end && !code.fragment) {
                code.conditional_jump=summary.conditional_jump;
                code.abi_edges=summary.abi_edges;
            }
        }
    }
    local_call_entries(code,call_entries);
    if (view==TransferView::Full && status==WalkEnd::Complete && !image.legacy_text && image.has_imports() &&
        !code.overlap && !code.fragment && !code.windowed && code.partial.empty() &&
        code.ops.size()<=metadata::Budget::runtime_instructions) {
        std::vector<FlowInstruction> flow;
        flow.reserve(code.ops.size());
        for (const auto &[ip,op]:code.ops) flow.push_back(op.as_flow(ip,image.pe.subsystem));
        metadata::language_transfer_notes(image,start,flow,code.switches,code.jumps,call_entries,code.transfers);
    }
    if (status==WalkEnd::Stopped && end && !code.fragment && code.partial=="interrupt transfer") {
        // Keep the coverage warning and the breakpoint. Only admit the
        // resume edge if it cannot introduce a previously unseen path.
        using Coverage=FunctionCode::Breakpoints;
        auto coverage=Coverage::Final;
        for (auto it=code.ops.begin();it!=code.ops.end();++it) {
            const auto &ins=it->second.ins;
            if (ins.mnemonic!=ZYDIS_MNEMONIC_INT3) continue;
            if (ins.length!=1) { coverage=Coverage::Unknown; break; }
            const auto ip=it->first+1;
            if (ip==*end) continue;
            const auto next=std::next(it);
            if (next==code.ops.end() || next->first!=ip) { coverage=Coverage::Unknown; break; }
            coverage=Coverage::Rejoined;
        }
        code.breakpoints=coverage;
    }
    return status;
}

// A previous flow query already walked every edge and resolved the indirect
// transfers. Inflate a complete listing in address order. Chained unwind
// records can place cold code on either side of the entry's extent.
// Abandon the whole replay if a boundary or transfer disagrees.
bool replay_listing(const Image &image,std::uint32_t start,std::uint32_t end,
                    const FlowListing &source,FunctionCode &code,unsigned split_budget) {
    if (source.ops.empty() || source.ops.size()>4096+split_budget ||
        (!source.partial.empty() && !source.switch_limited) ||
        source.resume || source.overlapping || source.ops.front().ip>start) return false;
    if (source.ops.size()>4096 && std::count_if(source.ops.begin(),source.ops.end(),
        [&](const auto &op){return op.ip>=start && op.ip<end;})>4096) return false;
    const auto bytes=image.at(start,true);
    if (bytes.size()<end-start || !image.contiguous_code(start,end-start)) return false;
    const auto &decoder=intel_decoder();
    bool targets=!source.switches.empty() || !source.jumps.empty();
    bool entry=false;
    FunctionRegions regions{image,{start,end},true};
    auto span=regions.initial;
    auto abandon=[&] {code.ops.clear();return false;};
    for (const auto &item:source.ops) {
        entry|=item.ip==start;
        if (item.ip<span.first || item.ip>=span.second) span=regions.locate(item.ip,true);
        if (item.ip>=span.second || item.length>span.second-item.ip) return abandon();
        const auto window=span==regions.initial ? bytes.subspan(item.ip-start) : image.at(item.ip,true);
        auto &op=code.ops.try_emplace(code.ops.end(),item.ip)->second;
        if (!decode_listed(image,item,window,op,decoder)) return abandon();
        if (op.direct) {
            // A listing can branch only to cold pieces encountered later
            // in address order. Use the same ownership check as discovery.
            if (*op.direct>=start && *op.direct<end) targets=true;
            else if (op.ins.meta.category!=ZYDIS_CATEGORY_CALL && regions.locate(*op.direct,true).second) {
                if (!std::ranges::binary_search(source.ops,*op.direct,{},&FlowInstruction::ip)) return abandon();
                targets=true;
            }
        }
    }
    if (!entry) return abandon();
    code.bound=end;
    code.partial=source.partial;
    code.conditional_jump=source.conditional_jump;
    code.abi_edges=source.abi_edges;
    code.switch_limited=source.switch_limited;
    code.has_targets=targets;
    code.switches=source.switches;
    code.jumps=source.jumps;
    code.byte_tables=source.byte_tables;
    code.transfers=source.transfers;
    local_call_entries(code,source.call_entries);
    return true;
}

// Resolve each direct transfer once, including calls into decoded code.
// The map's node addresses stay stable for the lifetime of the function.
void link_targets(FunctionCode &code) {
    code.cfg.reset();
    if (!code.has_targets)
        return;
    for (const auto &item : code.switches) {
        const auto &table = item.second;
        table.each_transfer([&](auto target,auto count) {
            const auto it=code.ops.find(target);
            if (it!=code.ops.end()) {
                it->second.incoming+=count;
                if (target<=item.first) code.back_edge=true;
            }
        });
    }
    for (const auto &[source,targets]:code.jumps)
        for (auto target:targets) {
            auto it=code.ops.find(target);
            if (it!=code.ops.end()) ++it->second.incoming;
            if (target<=source) code.back_edge=true;
        }
    for (auto &[ip, op] : code.ops) {
        if (!op.direct)
            continue;
        const auto target = code.ops.find(*op.direct);
        if (target != code.ops.end()) {
            op.destination = &target->second;
            ++op.destination->incoming;
            if (op.ins.meta.category!=ZYDIS_CATEGORY_COND_BR && op.ins.meta.category!=ZYDIS_CATEGORY_UNCOND_BR)
                op.destination->non_branch_entry=true;
            if (op.ins.meta.category != ZYDIS_CATEGORY_CALL && *op.direct <= ip)
                code.back_edge = true;
        }
    }
}

std::string integer(std::uint64_t n) { return n < 1000 ? std::to_string(n) : "0x" + hex_rva(n); }
std::string reg(ZydisRegister r) {
    const auto *name = ZydisRegisterGetString(r);
    return name ? name : "?";
}
std::string assembly_text(const ZydisFormatter &fmt, const Image &image, std::uint32_t ip, const FunctionOp &op,
                          bool compact,bool repeated) {
    std::array<char, 320> buf{};
    if (ZYAN_SUCCESS(ZydisFormatterFormatInstruction(&fmt, &op.ins, op.ops, op.ins.operand_count_visible, buf.data(),
                                                     buf.size(), image.pe.image_base + ip, nullptr)))
    {
        std::string line(buf.data());
        if (op.ins.operand_count_visible) {
            const auto name=import_target(image,ip,op.ins,op.ops[0],compact,repeated);
            if (!name.empty()) line.append(" ; ").append(name);
        }
        return line;
    }
    return "(unformatted instruction)";
}

std::string input_or_register(const FunctionOp &op,const ZydisDecodedOperand &v,ZydisRegister original) {
    for (unsigned i=0;i<op.object_inputs.size();++i)
        if (&v==&op.ops[i] && op.object_inputs[i]) return "arg"+std::to_string(op.object_inputs[i]);
    return reg(original);
}

std::string location(const Image &image, std::uint32_t ip, const FunctionOp &op, const ZydisDecodedOperand &v,
                     bool include_segment, std::string_view base_value = {}) {
    const auto &mem = v.mem;
    if (op.names && op.ins.mnemonic==ZYDIS_MNEMONIC_LEA && &v==&op.ops[1] &&
        base_value.empty() && !op.names->inputs[1].empty())
        return op.names->inputs[1];
    std::string expr;
    if (mem.base == ZYDIS_REGISTER_RIP || mem.base == ZYDIS_REGISTER_EIP) {
        ZyanU64 va;
        if (!ZYAN_SUCCESS(ZydisCalcAbsoluteAddress(&op.ins, &v, image.pe.image_base + ip, &va)))
            return {};
        const auto rva = image.from_va(va);
        expr = rva ? image.data_operand(*rva) : "0x" + hex_rva(va);
    } else {
        if (!base_value.empty())
            expr = base_value;
        else if (mem.base != ZYDIS_REGISTER_NONE)
            expr = input_or_register(op,v,mem.base);
        const bool fixed=op.fixed_index && mem.index!=ZYDIS_REGISTER_NONE;
        if (!fixed && mem.index != ZYDIS_REGISTER_NONE) {
            if (op.ins.mnemonic==ZYDIS_MNEMONIC_LEA && mem.base==mem.index && mem.scale &&
                base_value.empty() && expr==reg(mem.index)) {
                expr+="*"+std::to_string(mem.scale+1);
            } else {
                if (!expr.empty()) expr += "+";
                expr += reg(mem.index);
                if (mem.scale>1) expr += "*" + std::to_string(mem.scale);
            }
        }
        const auto d = fixed ? std::int64_t(op.index_displacement) : mem.disp.value;
        if (!d && expr.empty())
            expr = "0";
        else if (d && !image.legacy_text) {
            if (expr.empty() && mem.segment!=ZYDIS_REGISTER_FS && mem.segment!=ZYDIS_REGISTER_GS)
                expr=display::unsigned_hex(static_cast<std::uint64_t>(d),op.ins.address_width);
            else expr+=display::hex_offset(d,!expr.empty());
        }
        else if (d) {
            if (d < 0)
                expr += "-";
            else if (!expr.empty())
                expr += "+";
            expr += integer(d < 0 ? 0 - static_cast<std::uint64_t>(d) : static_cast<std::uint64_t>(d));
        }
        if (op.ins.address_width == 32)
            expr = "u32(" + expr + ")";
    }
    if (include_segment && (mem.segment == ZYDIS_REGISTER_FS || mem.segment == ZYDIS_REGISTER_GS))
        expr = reg(mem.segment) + (image.legacy_text ? ".base+(" + expr + ")" : ":[" + expr + "]");
    return expr;
}

std::string value(const Image &image, std::uint32_t ip, const FunctionOp &op, const ZydisDecodedOperand &v,
                  unsigned implied_width = 0, std::string_view base_value = {}) {
    if (v.type == ZYDIS_OPERAND_TYPE_REGISTER) {
        if (op.names) for (unsigned i=0;i<op.names->inputs.size();++i)
            if (&v==&op.ops[i] && !op.names->inputs[i].empty()) return op.names->inputs[i];
        return input_or_register(op,v,v.reg.value);
    }
    if (v.type == ZYDIS_OPERAND_TYPE_IMMEDIATE) {
        if (!image.legacy_text) return display::immediate(op,v);
        if (v.imm.is_signed && v.imm.value.s < 0)
            return "-" + integer(0 - v.imm.value.u);
        return integer(v.imm.value.u);
    }
    if (v.type == ZYDIS_OPERAND_TYPE_MEMORY) {
        if (op.names && !op.names->field.empty() && base_value.empty()) {
            if (op.names->floating_bits)
                return "bits"+std::to_string(op.names->floating_bits)+"("+op.names->field+")";
            return op.names->field;
        }
        if (op.names && base_value.empty()) {
            for (unsigned i=0;i<op.names->inputs.size();++i) {
                const auto &name=op.names->inputs[i];
                if (&v==&op.ops[i] && !name.empty()) {
                    if (op.names->address_base) {
                        base_value=name;
                        break;
                    }
                    if (v.size==implied_width) return name;
                    return "mem"+std::to_string(v.size)+"[&"+name+"]";
                }
            }
        }
        const auto addr = location(image, ip, op, v, true, base_value);
        if (!addr.empty()) {
            if (v.size == implied_width)
                return "[" + addr + "]";
            return "mem" + std::to_string(v.size) + "[" + addr + "]";
        }
    }
    return {};
}

const char *flags_test(ZydisMnemonic m) {
    return xref::conditions::forms[xref::conditions::jump_code(m)].compact;
}

constexpr ZyanU32 arithmetic_flags = ZYDIS_CPUFLAG_CF | ZYDIS_CPUFLAG_PF | ZYDIS_CPUFLAG_AF |
                                     ZYDIS_CPUFLAG_ZF | ZYDIS_CPUFLAG_SF | ZYDIS_CPUFLAG_OF;

// Unknown exits may consume any defined flag. The high half tracks
// explicit readers separately. An undefined write ends the previous
// defined value, but cannot prove what an actual reader will see (e.g.
// LAHF after TEST, or SETZ after IMUL). Only a defined write kills both.
constexpr ZyanU32 with_observer(ZyanU32 flags) {
    flags&=arithmetic_flags;
    return flags|(flags<<16);
}
constexpr ZyanU32 tracked_flags=with_observer(arithmetic_flags);
ZyanU32 written_flags(const ZydisAccessedFlags &f) {
    return with_observer(f.modified | f.set_0 | f.set_1 | f.undefined);
}

struct FlagAccess {
    ZyanU32 read = 0, overwritten = 0;
};

FlagAccess flag_access(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops=nullptr) {
    switch (ins.meta.category) {
    case ZYDIS_CATEGORY_CALL:
    case ZYDIS_CATEGORY_INTERRUPT:
    case ZYDIS_CATEGORY_SYSCALL:
    case ZYDIS_CATEGORY_SYSRET:
    case ZYDIS_CATEGORY_SYSTEM:
    case ZYDIS_CATEGORY_UINTR:
    case ZYDIS_CATEGORY_VTX:
    case ZYDIS_CATEGORY_SGX:
        return {arithmetic_flags, 0};
    default:
        break;
    }
    if (!ins.cpu_flags) return {};
    const auto &f = *ins.cpu_flags;
    const auto read=with_observer(f.tested&arithmetic_flags);
    const auto defined=with_observer((f.modified|f.set_0|f.set_1)&arithmetic_flags);
    if (scalar_compare_width(ins.mnemonic))
        return {read,defined};
    // Only unconditional writes qualify. For example, a zero effective
    // shift count preserves the entire prior state.
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_SHL: case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_SAR:
        if (!ops || !result_sets_zero_sign(ins,ops)) return {read,0};
        [[fallthrough]];
    case ZYDIS_MNEMONIC_IMUL: case ZYDIS_MNEMONIC_MUL: case ZYDIS_MNEMONIC_BT:
    case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR: case ZYDIS_MNEMONIC_TEST:
        return {read,defined|(f.undefined&arithmetic_flags)};
    case ZYDIS_MNEMONIC_ADC: case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SBB: case ZYDIS_MNEMONIC_SUB:
    case ZYDIS_MNEMONIC_CMP: case ZYDIS_MNEMONIC_NEG: case ZYDIS_MNEMONIC_INC: case ZYDIS_MNEMONIC_DEC:
    case ZYDIS_MNEMONIC_CLC: case ZYDIS_MNEMONIC_STC:
    case ZYDIS_MNEMONIC_CMC: case ZYDIS_MNEMONIC_SAHF:
        return {read,defined};
    default:
        return {read,0};
    }
}

ZyanU32 successor_flags(const FunctionOp &op, ZyanU32 fall, ZyanU32 target) {
    const auto &ins = op.ins;
    if (ins.meta.category == ZYDIS_CATEGORY_COND_BR)
        return fall | target;
    if (ins.meta.category == ZYDIS_CATEGORY_UNCOND_BR)
        return target;
    if (terminal(op))
        return ins.mnemonic == ZYDIS_MNEMONIC_RET && ins.meta.branch_type != ZYDIS_BRANCH_TYPE_FAR ? 0 : arithmetic_flags;
    return fall;
}

constexpr auto special_prefix = ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_BND | ZYDIS_ATTRIB_HAS_NOTRACK |
                                ZYDIS_ATTRIB_HAS_BRANCH_TAKEN | ZYDIS_ATTRIB_HAS_BRANCH_NOT_TAKEN;

// Calls need not consume every flag. Look only at the straight-line entry
// sequence of a direct callee. A near return can pass unmodified flags back
// to the caller. A branch or an unmodelled instruction may observe them all.
struct CallFlags {
    const Image &image;
    std::map<std::uint32_t,FlagAccess> cache;
    unsigned remaining=512;

    FlagAccess inspect(std::uint32_t ip,std::span<const FlowInstruction> landing={},std::uint32_t limit=UINT32_MAX,
                       bool precise=false) {
        FlagAccess result{};
        // A compact predicate can discard the writer entirely. At an
        // unknown exit even an explicit read of an undefined bit matters.
        const auto unknown=precise ? tracked_flags : arithmetic_flags;
        unsigned hops=0;
        auto start=ip;
        for (unsigned n=0;n<(precise ? 32u : 16u) && remaining;++n) {
            --remaining;
            if (!landing.empty() && (n==landing.size() || landing[n].ip!=ip)) break;
            const auto bytes=image.at(ip,true);
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand visible[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
            auto *ops=precise ? visible : nullptr;
            if (bytes.empty() || !intel_decoder().read(bytes,ins,ops) ||
                (limit && std::uint64_t(ip)+ins.length>limit)) break;
            if (!landing.empty() && landing[n].length!=ins.length) break;
            // Follow an exact forwarding sequence without assuming a new
            // ABI at every jump. Outside an established extent (limit=0),
            // admit only entry markers and jumps. A returning import may
            // preserve the bits, so its caller's observers still matter.
            if (precise && ins.mnemonic==ZYDIS_MNEMONIC_JMP) {
                if (hops++==4 || ins.operand_count_visible!=1 || (ins.attributes&special_prefix) ||
                    (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR && ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_SHORT) ||
                    !image.contiguous_code(ip,ins.length)) break;
                if (!ins.raw.imm[0].is_relative) {
                    if (image.sysv_abi() ? !import_target(image,ip,ins,ops[0],false,false).empty() :
                                           ordinary_import_transfer(image,ip,ins,ops[0])) return result;
                    break;
                }
                const auto target=std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s;
                if (target<0 || target>=image.pe.image_size) break;
                ip=static_cast<std::uint32_t>(target);
                if (ip<start || ip>=limit) {
                    const auto home=image.function_home(ip);
                    if (home && home->first!=ip) break;
                    start=ip;
                    limit=home ? home->second : 0;
                }
                continue;
            }
            if (!limit && ins.mnemonic!=ZYDIS_MNEMONIC_ENDBR64) break;
            if (ins.mnemonic==ZYDIS_MNEMONIC_RET && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR)
                return result;
            const auto step=flag_access(ins,ops);
            result.read|=step.read & ~result.overwritten;
            result.overwritten|=step.overwritten;
            if ((result.read|result.overwritten)==tracked_flags) return result;
            if (!step.overwritten) switch (ins.mnemonic) {
            case ZYDIS_MNEMONIC_ENDBR64: case ZYDIS_MNEMONIC_NOP:
            case ZYDIS_MNEMONIC_PUSH: case ZYDIS_MNEMONIC_POP:
            case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_LEA: case ZYDIS_MNEMONIC_MOVSX:
            case ZYDIS_MNEMONIC_MOVSXD: case ZYDIS_MNEMONIC_MOVZX:
                break;
            // Look past flag-neutral data operations. Requiring explicit
            // operands excludes the string instruction also named MOVSD.
            case ZYDIS_MNEMONIC_NOT: case ZYDIS_MNEMONIC_MOVD: case ZYDIS_MNEMONIC_MOVQ:
            case ZYDIS_MNEMONIC_MOVSS: case ZYDIS_MNEMONIC_MOVSD:
            case ZYDIS_MNEMONIC_MOVAPS: case ZYDIS_MNEMONIC_MOVAPD: case ZYDIS_MNEMONIC_MOVDQA:
            case ZYDIS_MNEMONIC_MOVUPS: case ZYDIS_MNEMONIC_MOVUPD: case ZYDIS_MNEMONIC_MOVDQU:
            case ZYDIS_MNEMONIC_PXOR: case ZYDIS_MNEMONIC_XORPS: case ZYDIS_MNEMONIC_XORPD:
            case ZYDIS_MNEMONIC_PSHUFD: case ZYDIS_MNEMONIC_UNPCKLPS: case ZYDIS_MNEMONIC_UNPCKLPD:
                if (ins.operand_count_visible && !step.read &&
                    (!ins.cpu_flags || !(written_flags(*ins.cpu_flags)&tracked_flags))) break;
                [[fallthrough]];
            default:
                // Scalar/vector arithmetic often precedes an integer
                // comparison. Only pass explicit flag-neutral operations.
                if (precise && ins.operand_count_visible && !step.read &&
                    (!ins.cpu_flags || !(written_flags(*ins.cpu_flags)&tracked_flags)) &&
                    (ins.meta.category==ZYDIS_CATEGORY_SSE || ins.meta.category==ZYDIS_CATEGORY_AVX ||
                     ins.meta.category==ZYDIS_CATEGORY_AVX2 || ins.meta.category==ZYDIS_CATEGORY_LOGICAL_FP ||
                     ins.meta.category==ZYDIS_CATEGORY_CONVERT || ins.meta.category==ZYDIS_CATEGORY_DATAXFER)) break;
                return {result.read | (unknown & ~result.overwritten),result.overwritten};
            }
            ip+=ins.length;
        }
        return {result.read | (unknown & ~result.overwritten),result.overwritten};
    }
    FlagAccess access(const FunctionOp &op) {
        if (!op.direct || op.ins.mnemonic!=ZYDIS_MNEMONIC_CALL ||
            op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return flag_access(op.ins,op.ops);
        if (auto it=cache.find(*op.direct);it!=cache.end()) return it->second;
        if (!remaining) return {arithmetic_flags,0};
        return cache.emplace(*op.direct,inspect(*op.direct)).first->second;
    }
    ZyanU32 before(const FunctionOp &op) {
        const auto f=access(op);
        return f.read | (op.live_flags_after & ~f.overwritten);
    }
};

// Propagate flag liveness backwards over decoded control flow. The sorted
// array gives each instruction at most one fall-through predecessor. Direct
// jumps into it share one linked list. An unknown exit can observe every bit.
void analyze_flags(const Image &image,FunctionCode &code) {
    CallFlags flags{image,{}};
    NoReturnCalls exits(image);
    unsigned exit_budget=512;
    const auto outside=[&](FunctionOp &op) -> ZyanU32 {
        if (op.remote_label) return op.live_flags_after;
        if (op.ins.meta.category==ZYDIS_CATEGORY_COND_BR && op.direct && !op.destination &&
            code.bound && !code.inferred && !code.windowed && !code.fragment && !code.overlap &&
            code.guard_entries_known() && !image.project &&
            (*op.direct<code.ops.begin()->first || *op.direct>=*code.bound) &&
            flags_test(op.ins.mnemonic) && !(op.ins.attributes&special_prefix)) {
            const auto exit=exits.branch_exit(*op.direct,exit_budget);
            op.exit_import=exit.slot;
            op.exit_stack=exit.stack;
            if (op.exit_import) {
                code.has_targets=true;
                return 0;
            }
        }
        return arithmetic_flags;
    };
    if (!code.back_edge) {
        // Reverse address order is a topological order when all internal
        // branches go forward. No graph allocation or worklist is needed.
        std::uint32_t next_ip = 0;
        ZyanU32 next_flags = arithmetic_flags;
        for (auto i = code.ops.rbegin(); i != code.ops.rend(); ++i) {
            auto &[ip, op] = *i;
            const auto target = op.destination && op.ins.meta.category != ZYDIS_CATEGORY_CALL
                ? flags.before(*op.destination) : outside(op);
            op.live_flags_after = successor_flags(op, ip + op.ins.length == next_ip ? next_flags : arithmetic_flags, target);
            next_flags = flags.before(op);
            next_ip = ip;
        }
        return;
    }
    struct Node {
        std::uint32_t ip;
        FunctionOp &op;
        FlagAccess access;
        ZyanU32 live_in = 0;
        int first_jump = -1, next_jump = -1;
        bool falls_through = false, queued = false;
    };
    std::vector<Node> nodes;
    nodes.reserve(code.ops.size());
    for (auto &[ip, op] : code.ops) {
        op.flow_index = static_cast<std::uint16_t>(nodes.size());
        nodes.push_back({ip, op, flags.access(op)});
    }

    std::vector<int> pending;
    pending.reserve(nodes.size());
    for (int i = 0; i < static_cast<int>(nodes.size()); ++i) {
        auto &n = nodes[i];
        const auto &ins = n.op.ins;
        const auto cat = ins.meta.category;
        ZyanU32 target_flags = outside(n.op);
        if ((cat == ZYDIS_CATEGORY_COND_BR || cat == ZYDIS_CATEGORY_UNCOND_BR) && n.op.destination) {
            auto &target = nodes[n.op.destination->flow_index];
            n.next_jump = target.first_jump;
            target.first_jump = i;
            target_flags = 0;
        }
        n.falls_through = !terminal(n.op) && i + 1 < static_cast<int>(nodes.size()) && nodes[i + 1].ip == n.ip + ins.length;
        const auto exit = successor_flags(n.op, n.falls_through ? 0 : arithmetic_flags, target_flags);
        n.op.live_flags_after = exit;
        n.live_in = n.access.read | (exit & ~n.access.overwritten);
        if (n.live_in) {
            n.queued = true;
            pending.push_back(i);
        }
    }
    auto propagate = [&](int i, ZyanU32 bits) {
        auto &n = nodes[i];
        const auto added = bits & ~n.op.live_flags_after;
        n.op.live_flags_after |= added;
        const auto needed = added & ~n.access.overwritten & ~n.live_in;
        if (needed) {
            n.live_in |= needed;
            if (!n.queued) {
                n.queued = true;
                pending.push_back(i);
            }
        }
    };
    while (!pending.empty()) {
        const int i = pending.back();
        pending.pop_back();
        const auto &n = nodes[i];
        nodes[i].queued = false;
        if (i && nodes[i - 1].falls_through)
            propagate(i - 1, n.live_in);
        for (int pred = n.first_jump; pred >= 0; pred = nodes[pred].next_jump)
            propagate(pred, n.live_in);
    }
}
std::string transfer(const FunctionOp &op, bool compact) {
    if (op.linked())
        return "goto L" + hex_rva(*op.direct) + (compact ? "" : ";");
    return compact ? "jmp +0x" + hex_rva(*op.direct) : "jump_to(image+0x" + hex_rva(*op.direct) + ");";
}

bool integer_operand(const ZydisDecodedOperand &operand) {
    if (operand.type == ZYDIS_OPERAND_TYPE_MEMORY || operand.type == ZYDIS_OPERAND_TYPE_IMMEDIATE)
        return true;
    if (operand.type != ZYDIS_OPERAND_TYPE_REGISTER)
        return false;
    const auto cls = ZydisRegisterGetClass(operand.reg.value);
    return cls == ZYDIS_REGCLASS_GPR8 || cls == ZYDIS_REGCLASS_GPR16 ||
           cls == ZYDIS_REGCLASS_GPR32 || cls == ZYDIS_REGCLASS_GPR64;
}

const char *compound_operator(ZydisMnemonic mnemonic) {
    switch (mnemonic) {
    case ZYDIS_MNEMONIC_ADD:  return "+";
    case ZYDIS_MNEMONIC_SUB:  return "-";
    case ZYDIS_MNEMONIC_XOR:  return "^";
    case ZYDIS_MNEMONIC_OR:   return "|";
    case ZYDIS_MNEMONIC_AND:  return "&";
    case ZYDIS_MNEMONIC_IMUL: return "*";
    default: return nullptr;
    }
}

bool extending_move(ZydisMnemonic m) {
    return m==ZYDIS_MNEMONIC_MOVZX || m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD;
}

bool integer_shift(ZydisMnemonic m) {
    return m==ZYDIS_MNEMONIC_SHL || m==ZYDIS_MNEMONIC_SHR || m==ZYDIS_MNEMONIC_SAR;
}

const char *scalar_update(ZydisMnemonic m) {
    switch (m) {
    case ZYDIS_MNEMONIC_ADDSD: case ZYDIS_MNEMONIC_ADDSS: return "+";
    case ZYDIS_MNEMONIC_SUBSD: case ZYDIS_MNEMONIC_SUBSS: return "-";
    case ZYDIS_MNEMONIC_MULSD: case ZYDIS_MNEMONIC_MULSS: return "*";
    case ZYDIS_MNEMONIC_DIVSD: case ZYDIS_MNEMONIC_DIVSS: return "/";
    default: return nullptr;
    }
}

std::string scalar_value(const Image &image, std::uint32_t ip, const FunctionOp &op,
                         const ZydisDecodedOperand &v, unsigned bits) {
    const auto type = "f" + std::to_string(bits);
    if (v.type == ZYDIS_OPERAND_TYPE_REGISTER) return reg(v.reg.value) + "." + type;
    if (op.names && op.names->floating_bits==bits && v.size==bits) return op.names->field;
    return type + "[" + location(image, ip, op, v, true) + "]";
}

// Only legacy XMM writes are confined to 128 bits. VEX and EVEX can
// clear upper lanes, and the same mnemonics can also refer to MMX.
bool xmm_operand(const ZydisDecodedOperand &arg) {
    return arg.type==ZYDIS_OPERAND_TYPE_REGISTER &&
           arg.reg.value>=ZYDIS_REGISTER_XMM0 && arg.reg.value<=ZYDIS_REGISTER_XMM15;
}
// MOVSD also names the implicit string transfer. Require the explicit
// SSE form. Register copies preserve the rest of the destination XMM,
// whereas memory loads clear it.
bool scalar_transfer(const FunctionOp &op) {
    const auto &ins=op.ins;
    if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || ins.operand_count_visible!=2) return false;
    const auto &a=op.ops[0],&b=op.ops[1];
    const bool dst=xmm_operand(a),src=xmm_operand(b);
    if (dst && src) return true;
    const auto &other=dst ? b : a;
    return (dst || src) && other.type==ZYDIS_OPERAND_TYPE_MEMORY &&
           other.size==(ins.mnemonic==ZYDIS_MNEMONIC_MOVSS ? 32 : 64);
}
bool whole_vector_move(ZydisMnemonic m) {
    return m==ZYDIS_MNEMONIC_MOVAPS || m==ZYDIS_MNEMONIC_MOVAPD || m==ZYDIS_MNEMONIC_MOVDQA ||
           m==ZYDIS_MNEMONIC_MOVUPS || m==ZYDIS_MNEMONIC_MOVUPD || m==ZYDIS_MNEMONIC_MOVDQU;
}

bool vector_transfer(const FunctionOp &op) {
    const auto &ins=op.ins;
    if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || ins.operand_count_visible!=2 ||
        (ins.attributes&special_prefix)) return false;
    const auto &a=op.ops[0],&b=op.ops[1];
    const bool dst=xmm_operand(a),src=xmm_operand(b);
    if (!dst && !src) return false;
    if (whole_vector_move(ins.mnemonic)) return a.size==128 && b.size==128;
    const auto &other=dst ? b : a;
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_PXOR: case ZYDIS_MNEMONIC_XORPS: case ZYDIS_MNEMONIC_XORPD:
        return dst && src && a.reg.value==b.reg.value;
    case ZYDIS_MNEMONIC_MOVQ:
        return (dst && src) || (other.size==64 && integer_operand(other));
    case ZYDIS_MNEMONIC_MOVD:
        return other.size==32 && integer_operand(other);
    case ZYDIS_MNEMONIC_MOVHPS: case ZYDIS_MNEMONIC_MOVHPD:
        return other.type==ZYDIS_OPERAND_TYPE_MEMORY && other.size==64;
    case ZYDIS_MNEMONIC_PUNPCKLQDQ:
        // The memory form reads a full 128 bits even though it only
        // inserts the low half. Do not shrink that access to a scalar.
        return dst && src;
    default: return false;
    }
}

std::string vector_statement(const Image &image,std::uint32_t ip,const FunctionOp &op,bool compact) {
    const auto &a=op.ops[0],&b=op.ops[1];
    const auto m=op.ins.mnemonic;
    const char *eq=compact ? "=" : " = ";
    const char *end=compact ? "" : ";";
    if (m==ZYDIS_MNEMONIC_PXOR || m==ZYDIS_MNEMONIC_XORPS || m==ZYDIS_MNEMONIC_XORPD)
        return reg(a.reg.value)+eq+"0"+end;
    if (m==ZYDIS_MNEMONIC_MOVQ || m==ZYDIS_MNEMONIC_MOVD) {
        const bool word=m==ZYDIS_MNEMONIC_MOVD;
        if (compact && !word && !op.names && xmm_operand(a) && xmm_operand(b) && a.reg.value==b.reg.value)
            return reg(a.reg.value)+".hi64=0";
        const auto low=xmm_operand(b) ? reg(b.reg.value)+(word ? ".lo32" : ".lo64") : value(image,ip,op,b);
        if (xmm_operand(a)) {
            const bool implicit=compact && !op.names && (word || b.type==ZYDIS_OPERAND_TYPE_MEMORY);
            const char *rest=implicit ? "}" : word ? ",0,0,0}" : ",0}";
            return reg(a.reg.value)+eq+"{"+low+rest+end;
        }
        const unsigned width=word ? 32 : 64;
        return value(image,ip,op,a,compact ? width : 0)+eq+low+end;
    }
    if (m==ZYDIS_MNEMONIC_PUNPCKLQDQ)
        return reg(a.reg.value)+".hi64"+eq+reg(b.reg.value)+".lo64"+end;
    if (m==ZYDIS_MNEMONIC_MOVHPS || m==ZYDIS_MNEMONIC_MOVHPD) {
        auto half=[&](const auto &v) {
            return xmm_operand(v) ? reg(v.reg.value)+".hi64" : value(image,ip,op,v,compact ? 64 : 0);
        };
        return half(a)+eq+half(b)+end;
    }
    const bool aligned=m==ZYDIS_MNEMONIC_MOVAPS || m==ZYDIS_MNEMONIC_MOVAPD || m==ZYDIS_MNEMONIC_MOVDQA;
    auto whole=[&](const auto &v) {
        if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || !aligned) return value(image,ip,op,v,compact ? 128 : 0);
        auto target=value(image,ip,op,v,128);
        return target.starts_with('[') ? "aligned128"+target : "aligned128("+target+")";
    };
    return whole(a)+eq+whole(b)+end;
}

// MOVQ followed by a write of the high half builds a two-lane value.
// Keep an intervening label, comment, or separate read of the same XMM.
bool vector_pair(const Image &image,const FunctionCode &code,const BodyRow &a,const BodyRow &b) {
    if (a.kind!=BodyRowKind::Vector || b.kind!=BodyRowKind::Vector ||
        a.op->ins.mnemonic!=ZYDIS_MNEMONIC_MOVQ || !xmm_operand(a.op->ops[0]) ||
        a.op->ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || b.op->incoming ||
        a.indented!=b.indented || a.rva+a.op->ins.length!=b.rva ||
        !xmm_operand(b.op->ops[0]) || a.op->ops[0].reg.value!=b.op->ops[0].reg.value ||
        code.transfers.contains(b.rva) ||
        (image.project && (!image.project->label(b.rva).empty() || image.project->has_comments()))) return false;
    const auto m=b.op->ins.mnemonic;
    return m==ZYDIS_MNEMONIC_MOVHPS || m==ZYDIS_MNEMONIC_MOVHPD ||
           (m==ZYDIS_MNEMONIC_PUNPCKLQDQ && b.op->ops[1].reg.value!=b.op->ops[0].reg.value);
}

std::string vector_lanes(const Image &image,std::uint32_t ip,const FunctionOp &a,
                         std::uint32_t next,const FunctionOp &b) {
    auto low=[&](std::uint32_t at,const FunctionOp &op) {
        const auto &v=op.ops[1];
        return xmm_operand(v) ? reg(v.reg.value)+".lo64" : value(image,at,op,v);
    };
    return reg(a.ops[0].reg.value)+"={"+low(ip,a)+","+low(next,b)+"}";
}

// Classify without formatting operands. This also establishes the function-wide
// inline-assembly scope when the caller requests just one page.
bool can_lift(const FunctionOp &op,bool tested_result=false) {
    const auto &ins = op.ins;
    const auto m = ins.mnemonic;
    if ((ins.attributes & special_prefix) || ins.meta.branch_type == ZYDIS_BRANCH_TYPE_FAR)
        return false;
    if (m == ZYDIS_MNEMONIC_RET)
        return !ins.operand_count_visible;
    if (m==ZYDIS_MNEMONIC_INT && op.no_return) return true;
    if (ins.meta.category == ZYDIS_CATEGORY_COND_BR)
        return op.direct && flags_test(m);
    if (m == ZYDIS_MNEMONIC_JMP || m == ZYDIS_MNEMONIC_CALL)
        return op.direct || (ins.operand_count_visible == 1 && op.ops[0].type != ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                             integer_operand(op.ops[0]));
    if (m == ZYDIS_MNEMONIC_PUSH || m == ZYDIS_MNEMONIC_POP)
        return ins.operand_width == 64 && op.ops[0].type == ZYDIS_OPERAND_TYPE_REGISTER && integer_operand(op.ops[0]);
    if (accumulator_extension(m).source != ZYDIS_REGISTER_NONE) return true;
    if (implicit_integer_math(ins))
        return !ins.cpu_flags || !(op.live_flags_after & written_flags(*ins.cpu_flags));
    if (m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC || m==ZYDIS_MNEMONIC_NEG || m==ZYDIS_MNEMONIC_NOT)
        return integer_operand(op.ops[0]) && (op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER ||
               m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC) &&
               (tested_result || !ins.cpu_flags || !(op.live_flags_after & written_flags(*ins.cpu_flags)));
    // Constant shifts and low-half products can stand alone when no
    // unrepresented condition depends on the flags. A zero effective
    // count or an instruction with a CL count may retain previous flags.
    if (integer_shift(m))
        return op.ops[0].size>=32 && result_sets_zero_sign(ins,op.ops) &&
               op.ops[1].imm.value.u<op.ops[0].size && (tested_result || !(op.live_flags_after&tracked_flags));
    if (m==ZYDIS_MNEMONIC_IMUL && ins.operand_count_visible==3)
        return op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[0].size>=32 &&
               op.ops[1].size==op.ops[0].size && op.ops[2].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
               (tested_result || !(op.live_flags_after&tracked_flags));
    if (scalar_update(m)) return true;
    if (m==ZYDIS_MNEMONIC_MOVSS || m==ZYDIS_MNEMONIC_MOVSD) return scalar_transfer(op);
    if ((m == ZYDIS_MNEMONIC_MOVAPD || m == ZYDIS_MNEMONIC_MOVAPS) &&
        op.ops[0].type == ZYDIS_OPERAND_TYPE_REGISTER && op.ops[1].type == ZYDIS_OPERAND_TYPE_REGISTER) return true;
    if (ins.operand_count_visible != 2 || !integer_operand(op.ops[0]) || !integer_operand(op.ops[1]))
        return false;
    switch (m) {
    case ZYDIS_MNEMONIC_MOV:
    case ZYDIS_MNEMONIC_LEA:
    case ZYDIS_MNEMONIC_MOVSX:
    case ZYDIS_MNEMONIC_MOVSXD:
    case ZYDIS_MNEMONIC_MOVZX:
    case ZYDIS_MNEMONIC_CMP:
    case ZYDIS_MNEMONIC_TEST:
        return true;
    default:
        return compound_operator(m) && (tested_result || !ins.cpu_flags ||
                                        !(op.live_flags_after & written_flags(*ins.cpu_flags)));
    }
}

char vector_logic(ZydisMnemonic m);

// Follow direct definitions while the existing row planner visits each
// decoded instruction. Stop on ANY other use of the same register, including
// partial writes. A scalar move by itself need not be floating-point data.
struct ScalarReads {
    unsigned live=0;
    std::array<FunctionOp *,16> load{};

    void step(FunctionOp &op,bool head) {
        if (head || op.non_branch_entry) live=0;
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        const bool move=m==ZYDIS_MNEMONIC_MOVSS || m==ZYDIS_MNEMONIC_MOVSD;
        if (!live && !move) return;
        if (move) op.scalar_input=false;
        if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
            (ins.attributes&(special_prefix|ZYDIS_ATTRIB_HAS_SEGMENT)) || !visible_data(ins) ||
            ins.meta.category==ZYDIS_CATEGORY_CALL || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE ||
            op.no_return || (move && !scalar_transfer(op))) {
            live=0;
            return;
        }
        if (m==ZYDIS_MNEMONIC_NOP) return;
        auto bits=scalar_compare_width(m);
        if (scalar_update(m) && ins.operand_count_visible==2) bits=op.ops[1].element_size;
        if (!bits && !move && !whole_vector_move(m) && !vector_logic(m) && !can_lift(op)) {
            live=0;
            return;
        }
        for (unsigned i=0;i<ins.operand_count_visible;++i) {
            const auto &v=op.ops[i];
            if (!xmm_operand(v)) continue;
            const unsigned id=v.reg.value-ZYDIS_REGISTER_XMM0;
            if (!(live&(1u<<id))) continue;
            if (bits==load[id]->ops[1].size &&
                (v.actions==ZYDIS_OPERAND_ACTION_READ || v.actions==ZYDIS_OPERAND_ACTION_READWRITE))
                load[id]->scalar_input=true;
            live&=~(1u<<id);
        }
        if (!move || op.folded || op.names || ins.address_width!=64 || ins.raw.disp.size!=32) return;
        const auto &dst=op.ops[0],&src=op.ops[1];
        if (!xmm_operand(dst) || dst.actions!=ZYDIS_OPERAND_ACTION_WRITE ||
            src.type!=ZYDIS_OPERAND_TYPE_MEMORY || src.actions!=ZYDIS_OPERAND_ACTION_READ ||
            src.mem.type!=ZYDIS_MEMOP_TYPE_MEM || src.mem.base!=ZYDIS_REGISTER_RIP ||
            src.mem.index!=ZYDIS_REGISTER_NONE || src.mem.segment!=ZYDIS_REGISTER_DS) return;
        const unsigned id=dst.reg.value-ZYDIS_REGISTER_XMM0;
        load[id]=&op;
        live|=1u<<id;
    }
};

std::size_t estimate(std::string_view text);

// Only terms that reached can_lift can enter an arithmetic expression.
// An earlier LEA uses its own PC and narrows before the comparison or update.
std::string move_input(const Image &image,std::uint32_t ip,const FunctionOp &op,bool compact,bool infer=false,std::string_view base={}) {
    const auto m=op.ins.mnemonic;
    const auto &src=op.ops[1];
    if (m==ZYDIS_MNEMONIC_LEA)
        return "u"+std::to_string(op.ops[0].size)+"("+location(image,ip,op,src,false)+")";
    auto input=value(image,ip,op,src,compact && (infer || extending_move(m)) ? src.size : 0,base);
    if (!extending_move(m)) return input;
    return std::string(m==ZYDIS_MNEMONIC_MOVZX ? "u" : "i")+std::to_string(src.size)+"("+input+")";
}

// Only ZF/SF can still be visible on a lifted ADD/SUB. Turn subtraction
// of a negative literal into addition without evaluating a signed negation.
const char *update_symbol(const FunctionOp &op,std::string &rhs) {
    const auto m=op.ins.mnemonic;
    if ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) &&
        op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && rhs.starts_with('-')) {
        rhs.erase(0,1);
        return m==ZYDIS_MNEMONIC_ADD ? "-" : "+";
    }
    return compound_operator(m);
}

enum class UpdatePart { Only, First, Last };

// Left-associated low halves can be combined at equal width. A shift sees
// the *truncated* intermediate register, including its original sign bit.
std::string update_value(const Image &image,std::uint32_t ip,const FunctionOp &op,bool compact,
                         std::string input={},const FunctionOp *seed=nullptr,
                         UpdatePart part=UpdatePart::Only) {
    const auto m=op.ins.mnemonic;
    const auto &dst=op.ops[0];
    const bool shift=integer_shift(m);
    const bool triple=m==ZYDIS_MNEMONIC_IMUL && op.ins.operand_count_visible==3;
    const bool direct=input.empty();
    const bool grouped=part==UpdatePart::Last;
    if (direct) input=triple ? value(image,ip,op,op.ops[1],compact ? dst.size : 0) : reg(dst.reg.value);
    const auto &last=op.ops[triple ? 2 : 1];
    auto rhs=value(image,ip,op,last,compact ? dst.size : 0);
    const auto symbol=shift ? (m==ZYDIS_MNEMONIC_SHL ? "<<" : ">>") : update_symbol(op,rhs);
    if (shift) {
        const auto type=std::string(m==ZYDIS_MNEMONIC_SAR ? "i" : "u")+std::to_string(dst.size)+"(";
        if (grouped || ((!direct || m==ZYDIS_MNEMONIC_SAR) && !input.starts_with(type)))
            input=type+input+")";
    } else if (seed && m==ZYDIS_MNEMONIC_IMUL && dst.size==64 &&
               (extending_move(seed->ins.mnemonic) || seed->ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE))
        input="u64("+input+")";
    else if (grouped) input="("+input+")";
    const auto space=!image.legacy_text || (compact && (part!=UpdatePart::Only || shift || triple)) ? "" : " ";
    return input+space+symbol+space+rhs;
}

std::string scale_statement(const Image &image,std::uint32_t ip,const FunctionOp &op,bool compact) {
    const auto m=op.ins.mnemonic;
    const bool multiply=m==ZYDIS_MNEMONIC_IMUL;
    const auto &dst=op.ops[0];
    const auto name=reg(dst.reg.value);
    const auto space=compact || !image.legacy_text ? "" : " ";
    const auto end=compact ? "" : ";";
    if (m!=ZYDIS_MNEMONIC_SAR && (!multiply || (op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
        op.ops[1].reg.value==dst.reg.value && value(image,ip,op,op.ops[1])==name))) {
        const auto symbol=multiply ? "*" : m==ZYDIS_MNEMONIC_SHL ? "<<" : ">>";
        return name+space+symbol+"="+space+value(image,ip,op,op.ops[multiply ? 2 : 1])+end;
    }
    return name+space+"="+space+update_value(image,ip,op,compact)+end;
}

bool update_seed(ZydisMnemonic m) {
    return m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_LEA || extending_move(m);
}

std::string update_expression(const Image &image,const FunctionCode &code,const BodyRow &row,bool compact) {
    auto it=code.ops.find(row.rva);
    const auto &first=it->second;
    const auto *seed=update_seed(first.ins.mnemonic) ? &first : nullptr;
    const bool chain=row.count==(seed ? 3 : 2);
    std::string input;
    if (seed) {
        input=move_input(image,row.rva,first,compact,true);
        ++it;
    }
    // Rows are already checked for width, adjacency and live flags.
    // Drop only a literal mask. Preserve the load and its original width.
    if (compact) {
        const auto &op=it->second;
        const auto &v=op.ops[1];
        const auto width=op.ops[0].size;
        if (v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            const bool mask=op.ins.mnemonic==ZYDIS_MNEMONIC_AND;
            if (!chain && mask && seed && seed->ins.mnemonic==ZYDIS_MNEMONIC_MOVZX &&
                !(fixed_width::low(seed->ops[1].size)&~v.imm.value.u)) return input;
            if (chain && row.op->ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                const auto m=row.op->ins.mnemonic;
                const auto last=row.op->ops[1].imm.value.u;
                if (mask && fixed_width::redundant_mask(m,width,last,v.imm.value.u,true))
                    return update_value(image,std::next(it)->first,*row.op,true,std::move(input),seed);
                if (m==ZYDIS_MNEMONIC_AND && fixed_width::redundant_mask(op.ins.mnemonic,width,v.imm.value.u,last,false))
                    return update_value(image,it->first,op,true,std::move(input),seed);
            }
        }
    }
    input=update_value(image,it->first,it->second,compact,std::move(input),seed,
                       chain ? UpdatePart::First : UpdatePart::Only);
    if (!chain) return input;
    ++it;
    return update_value(image,it->first,it->second,compact,std::move(input),seed,UpdatePart::Last);
}

std::string format_statement(const Image &image,std::uint32_t ip,const FunctionOp &op,
                             bool compact,bool repeated_call,bool visible) {
    const auto &ins = op.ins;
    const auto m = ins.mnemonic;
    const bool tight=compact || (visible && !image.legacy_text);
    const char *assign = tight ? "=" : " = ";
    const char *end = compact ? "" : ";";
    if (!image.legacy_text && display::liftable_vector(image,op)) {
        auto text=display::vector_statement(image,op,compact,[&](unsigned i){return value(image,ip,op,op.ops[i]);});
        if (!text.empty()) return text;
        const auto raw=assembly_text(intel_decoder().formatter,image,ip,op,compact,repeated_call);
        return compact ? raw : "asm { "+raw+" }";
    }
    if (!image.legacy_text && display::liftable_scalar(op))
        return display::scalar_statement(op,compact,[&](unsigned i){return value(image,ip,op,op.ops[i]);});
    if (m==ZYDIS_MNEMONIC_INT && op.no_return) return std::string("__fastfail(ecx)")+end;
    if (const auto ext = accumulator_extension(m); ext.source != ZYDIS_REGISTER_NONE) {
        const auto bits = ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64, ext.source);
        auto expression = "i" + std::to_string(bits) + "(" + reg(ext.source) + ")";
        if (ext.high) expression += (compact ? ">>" : " >> ") + std::to_string(bits - 1);
        return reg(ext.destination) + assign + expression + end;
    }
    if (implicit_integer_math(ins)) {
        const bool mulx = m == ZYDIS_MNEMONIC_MULX;
        const auto &src = op.ops[mulx ? 2 : 0];
        const auto bits = src.size;
        const char *low = bits == 64 ? "rax" : bits == 32 ? "eax" : bits == 16 ? "ax" : "al";
        const char *high = bits == 64 ? "rdx" : bits == 32 ? "edx" : bits == 16 ? "dx" : "ah";
        const char *comma = compact ? "," : ", ";
        const auto rhs = value(image, ip, op, src, compact ? bits : 0);
        const auto halves = std::string(high) + ":" + low;
        if (m == ZYDIS_MNEMONIC_DIV || m == ZYDIS_MNEMONIC_IDIV) {
            const auto dividend = bits == 8 ? "ax" : halves;
            return "(" + std::string(low) + comma + high + ")" + assign +
                   (m == ZYDIS_MNEMONIC_DIV ? "udivrem(" : "sdivrem(") + dividend + comma + rhs + ")" + end;
        }
        // Inputs are read before either output changes, including aliased MULX
        // operands. With identical destinations only the high half survives.
        const bool high_only = mulx && op.ops[0].reg.value == op.ops[1].reg.value;
        const auto result = mulx ? reg(op.ops[0].reg.value) : bits == 8 ? "ax" : halves;
        const auto pair = mulx && !high_only ? result + ":" + reg(op.ops[1].reg.value) : result;
        const char *fn = high_only ? "umulhi(" : m == ZYDIS_MNEMONIC_IMUL ? "smulwide(" : "umulwide(";
        return pair + assign + fn + (mulx ? high : low) + comma + rhs + ")" + end;
    }
    if (integer_shift(m) || (m==ZYDIS_MNEMONIC_IMUL && ins.operand_count_visible==3))
        return scale_statement(image,ip,op,compact);
    if ((m==ZYDIS_MNEMONIC_MOVSS || m==ZYDIS_MNEMONIC_MOVSD) && scalar_transfer(op)) {
        const unsigned bits=m==ZYDIS_MNEMONIC_MOVSS ? 32 : 64;
        const auto source=scalar_value(image,ip,op,op.ops[1],bits);
        if (op.ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY) {
            // A single-element C initializer zeroes all remaining lanes.
            // Spell them out if a field name conceals the source width.
            const char *rest=compact && !op.names ? "}" : bits==32 ? ",0,0,0}" : ",0}";
            return reg(op.ops[0].reg.value)+assign+"{"+source+rest+end;
        }
        // The source lane already states the store width.
        if (compact && !op.names && op.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY)
            return value(image,ip,op,op.ops[0],bits)+assign+source;
        return scalar_value(image,ip,op,op.ops[0],bits)+assign+source+end;
    }
    if (const auto symbol = scalar_update(m)) {
        const unsigned bits = op.ops[1].element_size;
        return scalar_value(image,ip,op,op.ops[0],bits) + (compact ? "" : " ") + symbol +
               (compact ? "=" : "= ") + scalar_value(image,ip,op,op.ops[1],bits) + end;
    }
    if (m == ZYDIS_MNEMONIC_MOVAPD || m == ZYDIS_MNEMONIC_MOVAPS)
        return reg(op.ops[0].reg.value) + assign + reg(op.ops[1].reg.value) + end;
    if (m == ZYDIS_MNEMONIC_RET)
        return compact ? "ret" : "ret();";
    if (m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC || m==ZYDIS_MNEMONIC_NEG || m==ZYDIS_MNEMONIC_NOT) {
        const auto dst=value(image,ip,op,op.ops[0]);
        if (m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC)
            return dst+(m==ZYDIS_MNEMONIC_INC ? "++" : "--")+end;
        return dst+assign+(m==ZYDIS_MNEMONIC_NEG ? "-" : "~")+dst+end;
    }
    if (ins.meta.category == ZYDIS_CATEGORY_COND_BR)
        return std::string("if (") + flags_test(m) + ") " + transfer(op, compact);
    if ((m==ZYDIS_MNEMONIC_CALL || (m==ZYDIS_MNEMONIC_JMP && !op.linked())) && op.direct) {
        if (compact) return std::string(m==ZYDIS_MNEMONIC_CALL ? "call " : "jmp ")+
                            image.compact_callee(*op.direct,repeated_call);
        auto name=image.display_name(*op.direct,256);
        if (name.empty()) name=debug::label(image,*op.direct,true,256);
        if (!image.legacy_text && !image.project)
            if (auto brief=short_symbol(name); !brief.empty()) name=std::move(brief);
        if (!name.empty()) {
            return std::string(m==ZYDIS_MNEMONIC_CALL ? "call(" : "jump_to(")+name+");";
        }
        if (const auto symbol=import_thunk_name(image,*op.direct); !symbol.empty()) {
            const auto dest="+0x"+hex_rva(*op.direct);
            return std::string(m==ZYDIS_MNEMONIC_CALL ? "call(image" : "jump_to(image")+dest+"); /* "+symbol+" */";
        }
    }
    if (m == ZYDIS_MNEMONIC_JMP && op.direct)
        return transfer(op, compact);
    if (m == ZYDIS_MNEMONIC_CALL && op.direct)
        return compact ? "call +0x" + hex_rva(*op.direct) : "call(sub_" + hex_rva(*op.direct) + ");";
    // A register fixes the width of a same-size copy or integer update.
    // Immediate stores and conversions still carry their own width.
    const bool paired_width = (compact || (tight && !op.names && !op.object_inputs[0] && !op.object_inputs[1])) &&
                              (m == ZYDIS_MNEMONIC_MOV || compound_operator(m));
    const auto lhs_width = paired_width && op.ops[1].type == ZYDIS_OPERAND_TYPE_REGISTER ? op.ops[1].size : 0;
    auto a = value(image, ip, op, op.ops[0], lhs_width);
    if (m == ZYDIS_MNEMONIC_PUSH || m == ZYDIS_MNEMONIC_POP)
        return std::string(m == ZYDIS_MNEMONIC_PUSH ? "push" : "pop") + (compact ? " " : "(") + a + (compact ? "" : ");");
    if (m == ZYDIS_MNEMONIC_CALL || m == ZYDIS_MNEMONIC_JMP) {
        if (auto name = import_target(image, ip, ins, op.ops[0],compact,repeated_call); !name.empty()) {
            if (compact && repeated_call && !image.symbols && !name.starts_with("+0x")) {
                const auto sep=name.find('!');
                if (sep!=name.npos && sep+1<name.size() && name[sep+1]!='#') {
                    if (auto slot=xref::static_address(image,ip,ins,op.ops[0])) {
                        const auto where="+0x"+hex_rva(*slot)+" -> ";
                        if (estimate(where)<estimate(std::string_view(name).substr(0,sep+1)))
                            name.replace(0,sep+1,where);
                    }
                }
            }
            a = image.symbols ? "got[" + name.substr(4) + "]" : "iat[" + name + "]";
        }
        if (compact)
            return std::string(m == ZYDIS_MNEMONIC_CALL ? "call " : "jmp ") + a;
        return std::string(m == ZYDIS_MNEMONIC_CALL ? "call(" : "jump_to(") + a + ");";
    }
    if (m == ZYDIS_MNEMONIC_LEA)
        return a + assign + location(image, ip, op, op.ops[1], false) + end;
    const auto rhs_width = paired_width && op.ops[0].type == ZYDIS_OPERAND_TYPE_REGISTER ? op.ops[0].size : 0;
    const bool cast = m == ZYDIS_MNEMONIC_MOVSX || m == ZYDIS_MNEMONIC_MOVSXD || m == ZYDIS_MNEMONIC_MOVZX;
    auto b = value(image, ip, op, op.ops[1], tight && cast ? op.ops[1].size : rhs_width);
    const bool same_reg = op.ops[0].type == ZYDIS_OPERAND_TYPE_REGISTER &&
                          op.ops[1].type == ZYDIS_OPERAND_TYPE_REGISTER && op.ops[0].reg.value == op.ops[1].reg.value;
    if (m == ZYDIS_MNEMONIC_MOV) {
        if (same_reg && op.ops[0].size == 32)
            return reg(ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64, op.ops[0].reg.value)) +
                   assign + "u32(" + b + ")" + end;
        return a + assign + b + end;
    }
    if (cast)
        return a + assign + (m == ZYDIS_MNEMONIC_MOVZX ? "u" : "i") + std::to_string(op.ops[1].size) + "(" + b + ")" + end;
    if (m == ZYDIS_MNEMONIC_CMP || m == ZYDIS_MNEMONIC_TEST) {
        const bool known=visible && !image.legacy_text && !op.names && !op.object_inputs[0] &&
            !op.object_inputs[1] && op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER;
        if (known && same_reg && m==ZYDIS_MNEMONIC_TEST) return "flags=test("+a+")"+end;
        return std::string(!image.legacy_text && tight ? "flags=" : "flags = ") + (m == ZYDIS_MNEMONIC_CMP ? "cmp" : "test") +
               (known ? "" : std::to_string(op.ops[0].size))+"("+a+(!image.legacy_text && tight ? "," : ", ")+b+")"+end;
    }
    if (same_reg && (m == ZYDIS_MNEMONIC_XOR || m == ZYDIS_MNEMONIC_SUB))
        return a + assign + "0" + end;
    const auto symbol=update_symbol(op,b);
    return a + (tight ? "" : " ") + symbol + (tight ? "=" : "= ") + b + end;
}

// Call argument substitution consumes a complete assignment. Its RHS
// must remain typed even when the original destination disappears.
std::string statement(const Image &image,std::uint32_t ip,const FunctionOp &op,
                      bool compact=false,bool repeated_call=false) {
    return format_statement(image,ip,op,compact,repeated_call,false);
}

// A contiguous single-entry loop with one conditional back edge can be
// written as do/while. Other control flow keeps its explicit jump targets.
using OpIterator = decltype(FunctionCode::ops)::iterator;

ZydisMnemonic opposite(ZydisMnemonic m) {
    return xref::conditions::opposite_jump(m);
}

// Bits 0..3 represent less, equal, greater and unordered. A pair of
// branches can select outcomes a single x86 condition cannot express.
unsigned float_outcomes(ZydisMnemonic branch) {
    return xref::conditions::floating_set(xref::conditions::jump_code(branch));
}

unsigned combined_outcomes(unsigned a,unsigned b,FunctionOp::Pair pair) {
    return pair==FunctionOp::Either ? a|b : (~a)&b;
}

bool branch_comparison(const FunctionOp &op,ZydisMnemonic j) {
    const auto m=op.ins.mnemonic;
    if (scalar_compare_width(m)) return !op.ins.avx.has_sae && float_outcomes(j);
    return (m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST) &&
        integer_operand(op.ops[0]) && integer_operand(op.ops[1]) &&
        comparison_supported(op,j) && comparison_supported(op,opposite(j));
}

std::string render_float_outcomes(unsigned outcomes,const std::string &a,const std::string &b,
                                  const FloatOperands &values={}) {
    // Unordered sets ZF, PF and CF. Each memory operand is evaluated once.
    switch (outcomes) {
    case 1: return a + " < " + b;
    case 2: return a + " == " + b;
    case 3: return a + " <= " + b;
    case 4: return a + " > " + b;
    case 5: return "islessgreater(" + a + ", " + b + ")";
    case 6: return a + " >= " + b;
    case 7: case 8:
        if (values[0].has_value()!=values[1].has_value())
            return std::string(outcomes==7 ? "!isnan(" : "isnan(")+(values[0] ? b : a)+")";
        return std::string(outcomes==7 ? "!" : "") +
            (a == b ? "isnan(" + a + ")" : "isunordered(" + a + ", " + b + ")");
    case 9: return "!(" + a + " >= " + b + ")";
    case 10: return "!islessgreater(" + a + ", " + b + ")";
    case 11: return "!(" + a + " > " + b + ")";
    case 12: return "!(" + a + " <= " + b + ")";
    case 13: return a + " != " + b;
    case 14: return "!(" + a + " < " + b + ")";
    default: return {};
    }
}

std::string float_condition(const Image &image, std::uint32_t ip, const FunctionOp &op, unsigned outcomes,
                            unsigned bits=0,const FloatOperands &values={}) {
    if (!bits) bits=scalar_compare_width(op.ins.mnemonic);
    const auto scalar=[&](unsigned i) {
        if (values[i]) return Image::float_text(*values[i],bits);
        return scalar_value(image,ip,op,op.ops[i],bits);
    };
    const auto a=scalar(0),b=scalar(1);
    return render_float_outcomes(outcomes,a,b,values);
}

struct ConditionInput {
    ZydisRegister reg=ZYDIS_REGISTER_NONE;
    std::string text;
    ByteStorage byte=ByteStorage::None;
    bool base=false;
};

// BT selects a bit modulo the register width. Its memory form can
// address a different word, and JBE would also read an older ZF.
bool register_bit_test(const FunctionOp &op,ZydisMnemonic branch) {
    if (op.ins.mnemonic!=ZYDIS_MNEMONIC_BT || op.ins.operand_count_visible!=2 ||
        (branch!=ZYDIS_MNEMONIC_JB && branch!=ZYDIS_MNEMONIC_JNB)) return false;
    const auto &word=op.ops[0],&index=op.ops[1];
    return word.type==ZYDIS_OPERAND_TYPE_REGISTER && (word.size==16 || word.size==32 || word.size==64) &&
           (index.type==ZYDIS_OPERAND_TYPE_IMMEDIATE ||
            (index.type==ZYDIS_OPERAND_TYPE_REGISTER && index.size==word.size));
}

// A branch testing a read-modify-write must consume the value of the
// write itself. Comparing the destination afterwards would reread memory.
// Keep a lock, a separately observed flag, or an alternate Jcc entry raw.
bool memory_test(const FunctionOp &writer,ZydisMnemonic branch) {
    const auto &ins=writer.ins;
    if (branch!=ZYDIS_MNEMONIC_JZ && branch!=ZYDIS_MNEMONIC_JNZ &&
        branch!=ZYDIS_MNEMONIC_JS && branch!=ZYDIS_MNEMONIC_JNS) return false;
    if (!ins.operand_count_visible || writer.ops[0].type!=ZYDIS_OPERAND_TYPE_MEMORY ||
        writer.ops[0].mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
        (ins.attributes&(special_prefix|ZYDIS_ATTRIB_HAS_REP|ZYDIS_ATTRIB_HAS_REPE|ZYDIS_ATTRIB_HAS_REPNE)) ||
        (writer.names && writer.names->floating_bits)) return false;
    const auto m=ins.mnemonic;
    if (m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC) return true;
    return ins.operand_count_visible==2 && (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB ||
           m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_XOR) &&
           integer_operand(writer.ops[1]);
}

std::string store_predicate(const Image &image,std::uint32_t ip,const FunctionOp &op,
                            ZydisMnemonic branch,bool compact,bool exact=false) {
    const auto m=op.ins.mnemonic;
    const auto &dst=op.ops[0];
    auto term=value(image,ip,op,dst);
    const bool unary=m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC;
    const auto step=unary || (!exact && (m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_ADD) &&
                              op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && op.ops[1].imm.value.u==1);
    if (step) {
        term.insert(0,m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_ADD ? "++" : "--");
    } else {
        auto rhs=value(image,ip,op,op.ops[1]);
        const auto symbol=exact ? compound_operator(m) : update_symbol(op,rhs);
        term="("+term+(compact ? "" : " ")+symbol+(compact ? "=" : "= ")+rhs+")";
    }
    if (branch==ZYDIS_MNEMONIC_JS || branch==ZYDIS_MNEMONIC_JNS)
        return "i"+std::to_string(dst.size)+"("+term+")"+(branch==ZYDIS_MNEMONIC_JS ? " < 0" : " >= 0");
    return term+(branch==ZYDIS_MNEMONIC_JZ ? " == 0" : " != 0");
}

// SETcc writes a single byte even when the comparison is wide. Preserve the
// write (including the untouched bytes) and give the comparison just one
// signedness and width. The memory operand is still read exactly once.
std::string memory_order_test(const Image &image,std::uint32_t ip,const FunctionOp &op,ZydisMnemonic branch) {
    if (op.ins.mnemonic!=ZYDIS_MNEMONIC_CMP || op.names || image.project) return {};
    const auto &a=op.ops[0],&b=op.ops[1];
    if (a.size!=b.size || !((a.type==ZYDIS_OPERAND_TYPE_MEMORY && b.type==ZYDIS_OPERAND_TYPE_REGISTER) ||
                           (a.type==ZYDIS_OPERAND_TYPE_REGISTER && b.type==ZYDIS_OPERAND_TYPE_MEMORY))) return {};
    const char *name;
    switch (branch) {
    case ZYDIS_MNEMONIC_JB:   name="ult"; break;
    case ZYDIS_MNEMONIC_JBE:  name="ule"; break;
    case ZYDIS_MNEMONIC_JNB:  name="uge"; break;
    case ZYDIS_MNEMONIC_JNBE: name="ugt"; break;
    case ZYDIS_MNEMONIC_JL:   name="slt"; break;
    case ZYDIS_MNEMONIC_JLE:  name="sle"; break;
    case ZYDIS_MNEMONIC_JNL:  name="sge"; break;
    case ZYDIS_MNEMONIC_JNLE: name="sgt"; break;
    default: return {};
    }
    return name+std::to_string(a.size)+"("+value(image,ip,op,a,a.size)+","+value(image,ip,op,b,b.size)+")";
}

std::string predicate(const Image &image, decltype(FunctionCode::ops)::const_iterator cmp, ZydisMnemonic branch,
                      bool compact, unsigned result_width=0,const ConditionInput *loaded=nullptr) {
    const auto &[ip, op] = *cmp;
    if (scalar_compare_width(op.ins.mnemonic)) return float_condition(image,ip,op,float_outcomes(branch));
    if (op.ins.mnemonic!=ZYDIS_MNEMONIC_CMP && op.ins.mnemonic!=ZYDIS_MNEMONIC_TEST &&
        memory_test(op,branch)) return store_predicate(image,ip,op,branch,compact);
    const auto &lhs = op.ops[0], &rhs = op.ops[1];
    // In a ternary the selected value can be wider than the memory read.
    const bool imply_width=compact && (!result_width || result_width==lhs.size);
    auto operand=[&](const auto &v,const auto &other) {
        if (loaded && v.type==ZYDIS_OPERAND_TYPE_REGISTER && v.reg.value==loaded->reg) return loaded->text;
        const auto width=imply_width && other.type==ZYDIS_OPERAND_TYPE_REGISTER ? other.size : 0;
        if (loaded && loaded->base && v.type==ZYDIS_OPERAND_TYPE_MEMORY)
            return value(image,ip,op,v,width,loaded->text);
        return value(image,ip,op,v,width);
    };
    auto left=operand(lhs,rhs),right=operand(rhs,lhs);
    if (op.ins.mnemonic==ZYDIS_MNEMONIC_CMP && lhs.size==8 && rhs.type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
        (branch==ZYDIS_MNEMONIC_JZ || branch==ZYDIS_MNEMONIC_JNZ)) {
        const auto byte=lhs.type==ZYDIS_OPERAND_TYPE_MEMORY && op.names ? op.names->byte :
                        loaded && lhs.type==ZYDIS_OPERAND_TYPE_REGISTER && lhs.reg.value==loaded->reg ?
                        loaded->byte : ByteStorage::None;
        const auto n=rhs.imm.value.u&UINT8_MAX;
        if (raw_byte_equality(byte,n))
            return "bits8("+left+")"+(branch==ZYDIS_MNEMONIC_JZ ? " == 0x" : " != 0x")+hex_rva(n);
    }
    if (op.ins.mnemonic==ZYDIS_MNEMONIC_BT) {
        const auto mask=lhs.size-1u;
        const auto bit=rhs.type==ZYDIS_OPERAND_TYPE_IMMEDIATE ?
            left+" & "+integer(std::uint64_t{1}<<(rhs.imm.value.u&mask)) :
            "(u"+std::to_string(lhs.size)+"("+left+") >> ("+right+" & "+std::to_string(mask)+")) & 1";
        if (compact) return branch==ZYDIS_MNEMONIC_JB ? bit : "!("+bit+")";
        return "("+bit+")"+(branch==ZYDIS_MNEMONIC_JB ? " != 0" : " == 0");
    }
    const bool plain_test=!image.legacy_text && !loaded && !op.names && !op.object_inputs[0] &&
        lhs.type==ZYDIS_OPERAND_TYPE_REGISTER && (rhs.type==ZYDIS_OPERAND_TYPE_IMMEDIATE ||
        (rhs.type==ZYDIS_OPERAND_TYPE_REGISTER && rhs.reg.value==lhs.reg.value));
    if ((compact || plain_test) && (branch == ZYDIS_MNEMONIC_JZ || branch == ZYDIS_MNEMONIC_JNZ)) {
        if (op.ins.mnemonic == ZYDIS_MNEMONIC_TEST) {
            if (left != right) {
                const auto mask = left + " & " + right;
                return branch == ZYDIS_MNEMONIC_JZ ? "!(" + mask + ")" : mask;
            }
            return branch == ZYDIS_MNEMONIC_JZ ? "!" + left : left;
        }
        if (op.ops[1].type == ZYDIS_OPERAND_TYPE_IMMEDIATE && !op.ops[1].imm.value.u)
            return branch == ZYDIS_MNEMONIC_JZ ? "!" + left : left;
    }
    if (op.ops[1].type == ZYDIS_OPERAND_TYPE_IMMEDIATE && op.ops[1].imm.is_signed && op.ops[1].imm.value.s < 0)
        right = "u" + std::to_string(op.ops[0].size) + "(" + right + ")";
    const auto immediate=rhs.type==ZYDIS_OPERAND_TYPE_IMMEDIATE ? std::optional{rhs.imm.value.u} : std::nullopt;
    return comparison_condition(op.ins.mnemonic, branch, op.ops[0].size, std::move(left), std::move(right),immediate).value();
}

// Return the number of instructions skipped by this forward branch only if
// its body is contiguous and has no other entry or control transfer.
unsigned guarded_span(const FunctionCode &code, OpIterator branch) {
    const auto &op = branch->second;
    auto expected = branch->first + op.ins.length;
    const auto end = *op.direct;
    if (!code.guard_entries_known() || end <= expected || !op.destination)
        return 0;
    unsigned count = 0;
    for (auto it = std::next(branch); it != code.ops.end() && it->first == expected && expected < end; ++it) {
        const auto bypass=op.pair==FunctionOp::Bypass && !count;
        if (!count && !bypass && !it->second.incoming && it->second.ins.mnemonic==ZYDIS_MNEMONIC_INT3 &&
            it->second.ins.length==1 && end==expected+1) return 1;
        if (it->second.incoming!=unsigned(bypass) || terminal(it->second) ||
            it->second.ins.meta.category == ZYDIS_CATEGORY_COND_BR)
            return 0;
        expected += it->second.ins.length;
        ++count;
    }
    return expected == end ? count : 0;
}

// The first taken edge must bypass the second comparison completely. Keeping
// the conditions in execution order preserves short-circuit memory reads.
void join_previous(const FunctionCode &code, OpIterator cmp, OpIterator branch) {
    auto &op = branch->second;
    if (cmp == code.ops.begin() || cmp->second.incoming || !op.destination || *op.direct <= branch->first)
        return;
    const auto prior = std::prev(cmp);
    auto &previous = prior->second;
    if (prior->first + previous.ins.length != cmp->first || previous.destination != op.destination ||
        !previous.comparisons || previous.comparisons >= 4 || previous.guard || previous.pair!=FunctionOp::Single)
        return;
    op.comparisons += previous.comparisons;
    previous.folded = true;
    // Keep the physical edge count immutable. A later fields query checks
    // the original loop predecessors, even after a cached body was rendered.
}

// A single comparison can branch twice, e.g. JP then JNE to the
// same label, or JP over JE. Preserve the one physical memory read.
void pair_float_branches(FunctionCode &code,OpIterator first,OpIterator second) {
    auto &a=first->second,&b=second->second;
    const auto after=std::uint64_t(second->first)+b.ins.length;
    if (first==code.ops.begin() || !a.direct || !a.destination || !b.destination ||
        *b.direct==after || a.incoming || a.folded || a.guard ||
        (a.ins.attributes&special_prefix) || first->first+a.ins.length!=second->first ||
        code.overlap || code.fragment || !code.guard_entries_known()) return;
    const auto x=float_outcomes(a.ins.mnemonic), y=float_outcomes(b.ins.mnemonic);
    if (!x || !y) return;
    const auto cmp=std::prev(first);
    auto &c=cmp->second;
    if (cmp->first+c.ins.length!=first->first || c.folded || c.ins.avx.has_sae ||
        (c.ins.attributes&special_prefix) || !scalar_compare_width(c.ins.mnemonic) ||
        !c.ins.cpu_flags || (b.live_flags_after&written_flags(*c.ins.cpu_flags))) return;
    const auto pair=a.destination==b.destination ? FunctionOp::Either : FunctionOp::Bypass;
    if (pair==FunctionOp::Bypass && *a.direct!=after) return;
    const auto outcomes=combined_outcomes(x,y,pair);
    if (!outcomes || outcomes==15) return;
    c.folded=a.folded=true;
    // A shared backward target may already have made the first jump
    // a loop latch. The complete comparison now ends at the second.
    if (a.loop_latch) {
        a.loop_latch=false;
        b.loop_latch=true;
        if (b.destination->incoming==2) b.destination->hide_label=true;
    }
    b.comparisons=1;
    b.pair=pair;
    if (pair==FunctionOp::Bypass && a.destination->incoming==1) a.destination->hide_label=true;
}

ZydisRegister full_register(ZydisRegister reg) {
    return enclosing64(reg);
}

// These transfers preserve flags and change only operand zero. MOVSD
// must have explicit XMM operands to rule out the implicit string copy.
bool flag_transfer(const FunctionOp &op) {
    if (op.ins.operand_count_visible!=2) return false;
    const auto m=op.ins.mnemonic;
    return (update_seed(m) && integer_operand(op.ops[0]) && integer_operand(op.ops[1])) ||
        vector_transfer(op) || ((m==ZYDIS_MNEMONIC_MOVSS || m==ZYDIS_MNEMONIC_MOVSD) && scalar_transfer(op));
}

// Schedulers can put independent transfers between CMP/TEST and the
// consuming branch, CMOV or SETcc.
// Only sink a pure register comparison. The moves stay in place and no
// other instruction may read its flags or change either input, even AL/AH.
void delayed_comparison(const Image &image,FunctionCode &code,OpIterator branch,ZydisMnemonic j) {
    auto &test=branch->second;
    // link_targets counts switch cases and recovered jumps alongside
    // direct edges. Only an entry inside this span can bypass its CMP.
    if (code.fragment || code.overlap || !code.guard_entries_known() || test.incoming || test.non_branch_entry ||
        code.transfers.contains(branch->first) || (code.windowed && (!code.switches.empty() || !code.jumps.empty()))) return;
    std::array<ZydisRegister,6> changed;
    auto it=branch;
    for (unsigned n=0;it!=code.ops.begin();++n) {
        const auto next=it->first;
        auto &[ip,op]=*--it;
        const auto &ins=op.ins;
        if (ip+ins.length!=next || op.folded || (ins.attributes&special_prefix) || code.transfers.contains(ip) ||
            ins.operand_count_visible!=2) return;
        const auto &dst=op.ops[0],&src=op.ops[1];
        const auto m=ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_TEST || m==ZYDIS_MNEMONIC_CMP) {
            // An edge to the comparison itself still executes it. Keep
            // its label, and never admit an edge to an intervening move.
            const bool case_head=(!code.switches.empty() || !code.jumps.empty()) && !op.non_branch_entry &&
                                 !op.hide_label && !op.loop_head && !op.guard_end && !image.project;
            if (!n || (op.incoming && test.ins.meta.category!=ZYDIS_CATEGORY_CMOV && !case_head) ||
                !ins.cpu_flags || (test.live_flags_after & written_flags(*ins.cpu_flags)) ||
                dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || src.type==ZYDIS_OPERAND_TYPE_MEMORY ||
                !integer_operand(dst) || !integer_operand(src) ||
                !comparison_supported(op,j) || !comparison_supported(op,opposite(j)) ||
                (image.project && (!image.project->label(ip).empty() || !image.project->comment(ip).empty()))) return;
            const auto a=full_register(dst.reg.value);
            const auto b=src.type==ZYDIS_OPERAND_TYPE_REGISTER ? full_register(src.reg.value) : ZYDIS_REGISTER_NONE;
            for (unsigned i=0;i<n;++i)
                if (changed[i]==a || (b!=ZYDIS_REGISTER_NONE && changed[i]==b)) return;
            op.folded=true;
            test.compare_back=static_cast<std::uint8_t>(n+1);
            return;
        }
        if (op.incoming || op.non_branch_entry || n==changed.size()) return;
        if (!flag_transfer(op)) return;
        changed[n]=dst.type==ZYDIS_OPERAND_TYPE_REGISTER ? full_register(dst.reg.value) : ZYDIS_REGISTER_NONE;
    }
}

bool comparison_dies(const FunctionCode &code,OpIterator branch,CallFlags &proof);

// A more precise live-out can expose an entire short-circuit expression.
// Decide this before shaping guards or scheduling loops. Report whether
// the compact and detailed plans have to be cached separately.
bool shape_branches(const Image &image,FunctionCode &code,std::uint32_t entry,bool compact,
                    const std::unordered_set<std::uint32_t> &noise) {
    std::optional<CallFlags> proof;
    bool separate=false;
    const auto consumed=[&](OpIterator branch,const FunctionOp &writer) {
        const auto live=branch->second.live_flags_after & written_flags(*writer.ins.cpu_flags);
        if (!live) return true;
        if ((!compact && separate && (image.legacy_text || image.is_macho())) || (live&~arithmetic_flags) || image.project || code.windowed ||
            code.fragment || code.overlap || !code.guard_entries_known() ||
            (writer.ins.mnemonic!=ZYDIS_MNEMONIC_CMP && writer.ins.mnemonic!=ZYDIS_MNEMONIC_TEST)) return false;
        if (!proof) {
            // Linear allowance for repeated guards, capped for long or
            // branching paths. Exhaustion leaves the original pair intact.
            proof.emplace(image).remaining+=static_cast<unsigned>(std::min<std::size_t>(code.ops.size()*4,4096));
        }
        if (!comparison_dies(code,branch,*proof)) return false;
        // Both layouts can consume the same proof. Keep the legacy
        // detailed representation and its independent cache identity.
        if (!image.legacy_text && !image.is_macho()) return true;
        separate=true;
        return compact;
    };
    for (auto it = code.ops.begin(); it != code.ops.end(); ++it) {
        auto &[ip, op] = *it;
        if (noise.contains(ip)) continue;
        const auto kind=op.ins.meta.category;
        if ((op.ins.attributes&ZYDIS_ATTRIB_HAS_SIB) && !op.index_checked &&
            op.ins.operand_count_visible==2 && code.ops.begin()->first==entry) {
            // Plain stack slots also have a SIB byte. Avoid a call for them.
            const auto &v=op.ops[op.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY ? 0 : 1];
            if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && v.mem.index!=ZYDIS_REGISTER_NONE)
                resolve_index(image,code,it);
        }
        // A memory CMOV reads the source even if the predicate is false.
        // Never turn that load into a conditional read.
        if (kind==ZYDIS_CATEGORY_SETCC ||
            (kind==ZYDIS_CATEGORY_CMOV && op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER)) {
            if (!op.incoming && !op.folded && !(op.ins.attributes&special_prefix)) {
                const auto branch=branch_for_select(op.ins.mnemonic);
                if (branch!=ZYDIS_MNEMONIC_INVALID)
                    delayed_comparison(image,code,it,branch);
            }
            continue;
        }
        if (!code.has_targets) continue;
        const auto following = std::next(it);
        // The next displayed instruction already is this jump's destination.
        // Keep landing labels that another known transfer can use.
        if (op.ins.mnemonic == ZYDIS_MNEMONIC_JMP && op.direct && following != code.ops.end() &&
            following->first == *op.direct && following->first!=entry && !(op.ins.attributes & special_prefix) &&
            op.ins.meta.branch_type != ZYDIS_BRANCH_TYPE_FAR) {
            op.folded = true;
            if (following->second.incoming == 1)
                following->second.hide_label = true;
            continue;
        }
        if (op.ins.meta.category != ZYDIS_CATEGORY_COND_BR || !op.direct || !flags_test(op.ins.mnemonic) ||
            (op.ins.attributes & special_prefix))
            continue;
        if (it != code.ops.begin() && !op.incoming) {
            auto &[prev, cmp] = *std::prev(it);
            if (cmp.ins.meta.category==ZYDIS_CATEGORY_COND_BR) {
                pair_float_branches(code,std::prev(it),it);
            } else if (prev + cmp.ins.length == ip && cmp.ins.cpu_flags && !(cmp.ins.attributes & special_prefix) &&
                consumed(it,cmp)) {
                if (branch_comparison(cmp,op.ins.mnemonic) || (!cmp.folded && op.linked() && !code.overlap && !code.fragment &&
                    code.guard_entries_known() &&
                    (memory_test(cmp,op.ins.mnemonic) || register_bit_test(cmp,op.ins.mnemonic)) &&
                    !code.transfers.contains(prev) &&
                    (!image.project || (image.project->label(ip).empty() && !image.project->has_comments())))) {
                    cmp.folded = true;
                    op.comparisons = 1;
                    join_previous(code, std::prev(it), it);
                } else if (op.linked() && code.guard_entries_known() && !code.fragment &&
                           (op.ins.mnemonic==ZYDIS_MNEMONIC_JZ || op.ins.mnemonic==ZYDIS_MNEMONIC_JNZ ||
                            op.ins.mnemonic==ZYDIS_MNEMONIC_JS || op.ins.mnemonic==ZYDIS_MNEMONIC_JNS) &&
                           result_sets_zero_sign(cmp.ins,cmp.ops)) {
                    // Keep the update. Only this following Jcc reads its
                    // flags, and it can test the destination directly.
                    op.tests_result=true;
                }
            }
            if ((op.destination || op.exit_import) && !op.comparisons && !op.tests_result && !op.folded)
                delayed_comparison(image,code,it,op.ins.mnemonic);
            // For a partial listing keep a live flag branch targeting a
            // terminal instruction explicit. A one-byte skip over INT3 can
            // still describe the breakpoint itself.
            const bool skips_breakpoint=following!=code.ops.end() &&
                following->second.ins.mnemonic==ZYDIS_MNEMONIC_INT3;
            if (op.comparisons || op.tests_result || op.compare_back ||
                ((code.partial.empty() || skips_breakpoint || (op.destination && !terminal(*op.destination))) &&
                 !code.overlap && !code.fragment && (!code.windowed || (code.jumps.empty() && code.switches.empty())))) {
                if (const auto count = guarded_span(code, it)) {
                    if (skips_breakpoint && image.project) continue;
                    op.guard = true;
                    // An E8 action needs its own row until call input recovery
                // has visited it. Compact rendering can join the guard and
                // that row afterwards, with both instruction origins intact.
                const bool pending_call=count==1 && following->second.direct &&
                    following->second.ins.meta.category==ZYDIS_CATEGORY_CALL &&
                    !image.project && !image.go_code(entry);
                if (count == 1 && !pending_call && (skips_breakpoint || can_lift(following->second))) {
                        op.inline_guard = true;
                        following->second.folded = true;
                    } else op.destination->guard_end = true;
                    if (op.destination->incoming == op.branch_edges())
                        op.destination->hide_label = true;
                }
            }
        }
        const auto target = *op.direct;
        if (target >= ip || ip - target > 2048)
            continue;
        auto body = code.ops.find(target);
        if (body == code.ops.end())
            continue;
        auto expected = target;
        for (; body != it && body->first == expected; ++body) {
            if ((body->first != target && body->second.incoming) || terminal(body->second) ||
                body->second.ins.meta.category == ZYDIS_CATEGORY_COND_BR)
                break;
            expected += body->second.ins.length;
        }
        if (body == it && expected == ip && !op.incoming) {
            op.destination->loop_head = true;
            op.loop_latch = true;
            if (op.destination->incoming == 1)
                op.destination->hide_label = true;
        }
    }
    return separate;
}

std::size_t estimate(std::string_view text) {
    // Decimal groups (including the digits inside hex literals), register
    // names and punctuation runs have different token boundaries in code.
    static constexpr auto classes=[] {
        std::array<std::uint8_t,256> table;
        table.fill(3);
        for (unsigned i='0';i<='9';++i) table[i]=0;
        for (unsigned i='A';i<='Z';++i) table[i]=1;
        for (unsigned i='a';i<='z';++i) table[i]=1;
        table['_']=1;
        table[' ']=table['\t']=2;
        return table;
    }();
    const auto kind=[](char ch){return classes[static_cast<unsigned char>(ch)];};
    std::size_t cost = 0;
    for (std::size_t i = 0; i < text.size();) {
        const auto k = kind(text[i]);
        const auto first = i++;
        while (i < text.size() && kind(text[i]) == k)
            ++i;
        const auto n = i - first;
        const bool space=first && text[first-1]==' ';
        if (k == 0)
            cost += (n + 2) / 3 + space;
        else if (k == 1) {
            const auto word = text.substr(first, n);
            // Common register names and mnemonic components are subwords.
            // A leading space changes the tokenization of some registers.
            if (n<3) ++cost;
            else if (n==3) {
                const bool pair=word=="rbx" || word=="rcx" || word=="rdx" || word=="rdi" ||
                    word=="rsi" || word=="rbp" || word=="shl" || word=="cdq" || word=="cqo" ||
                    word=="sbb" || word=="zmm" || word=="XMM" || word=="RAX" || word=="EAX" ||
                    (space && (word=="rax" || word=="ymm")) ||
                    (word[0]=='j' && word!="jmp");
                cost+=1+pair;
            }
            else if (word.starts_with("cmov") || word=="movsxd") cost+=3;
            else if (word.starts_with("set")) cost+=2;
            else if (word=="qword" || word=="movzx" || word=="movsx" || word=="movq" ||
                     word=="movd" || word=="pxor" || word=="imul" || word=="xchg") cost+=2;
            else if (word=="movdqa" || word=="movdqu" || word=="shufps" || word=="shufpd" ||
                     word=="mulpd" || word=="movapd" || word=="sqrtps") cost+=3;
            else if (word=="sqrtsd" || word=="sqrtpd") cost+=4;
            else if (word.starts_with("cvt") || word.starts_with("vcvt"))
                cost+=3+(word[0]=='v')+(word.find("tt")!=word.npos);
            else if (word.starts_with("punpck") || word.starts_with("unpck")) cost+=5;
            else if (word.ends_with("ss") || word.ends_with("sd") || word.ends_with("ps") ||
                     word.ends_with("pd")) cost+=(word.front()=='v' || word.starts_with("ucom") ? 3 : 2);
            else if (word=="arguments" || word=="assumes" || word=="assembly" ||
                     word=="aligned" || word=="constants") ++cost;
            else cost+=(n+5)/6;
        } else if (k == 3) {
            const auto punctuation=text.substr(first,n), next=text.substr(i);
            const bool typed=next.size()>1 && (next[0]=='u' || next[0]=='i' || next[0]=='f') && kind(next[1])==0;
            // A dot and a lane selector normally form one token. Do not
            // count an adjacent brace/operator as another free delimiter.
            const bool joined=!space && n==1 &&
                (((punctuation[0]=='(' || punctuation[0]=='[') &&
                  (next.starts_with("arg") || (punctuation[0]=='(' && next.starts_with("mem")) ||
                   next.starts_with("min(") || next.starts_with("max(") || typed)) ||
                 (punctuation[0]=='.' && (typed || next.starts_with("lo") ||
                  (!next.empty() && next[0]>='w' && next[0]<='z'))) ||
                 (punctuation[0]=='=' && typed));
            cost+=punctuation==")))" || punctuation=="))))" || punctuation=="]=(" ? 1 : (n+1)/2-joined;
        }
    }
    return cost;
}
// Keep native assembly views in their original Intel format. In explanations
// small counts and displacements fit in decimal and long addresses need no padding.
const ZydisFormatter &explain_formatter(const ZydisDecodedInstruction &ins) {
    struct Formats {
        std::array<ZydisFormatter, 4> table;
        Formats() {
            for (unsigned i = 0; i < table.size(); ++i) {
                auto &fmt = table[i];
                ZydisFormatterInit(&fmt, ZYDIS_FORMATTER_STYLE_INTEL);
                ZydisFormatterSetProperty(&fmt, ZYDIS_FORMATTER_PROP_ADDR_PADDING_ABSOLUTE, ZYDIS_PADDING_DISABLED);
                ZydisFormatterSetProperty(&fmt, ZYDIS_FORMATTER_PROP_DISP_PADDING, ZYDIS_PADDING_DISABLED);
                ZydisFormatterSetProperty(&fmt, ZYDIS_FORMATTER_PROP_IMM_PADDING, ZYDIS_PADDING_DISABLED);
                ZydisFormatterSetProperty(&fmt, ZYDIS_FORMATTER_PROP_HEX_UPPERCASE, ZYAN_FALSE);
                if (i & 1) {
                    ZydisFormatterSetProperty(&fmt, ZYDIS_FORMATTER_PROP_IMM_BASE, ZYDIS_NUMERIC_BASE_DEC);
                    ZydisFormatterSetProperty(&fmt, ZYDIS_FORMATTER_PROP_IMM_SIGNEDNESS, ZYDIS_SIGNEDNESS_AUTO);
                }
                if (i & 2)
                    ZydisFormatterSetProperty(&fmt, ZYDIS_FORMATTER_PROP_DISP_BASE, ZYDIS_NUMERIC_BASE_DEC);
            }
        }
    };
    static const Formats formats;
    const auto small = [&](const auto &imm) {
        if (!imm.size || imm.value.u < 1000)
            return true;
        const auto m = ins.mnemonic;
        return imm.is_signed && imm.value.s >= -999 && imm.value.s < 0 &&
               (m == ZYDIS_MNEMONIC_ADD || m == ZYDIS_MNEMONIC_SUB || m == ZYDIS_MNEMONIC_CMP || m == ZYDIS_MNEMONIC_IMUL);
    };
    const auto d = ins.raw.disp.value;
    return formats.table[unsigned(small(ins.raw.imm[0]) && small(ins.raw.imm[1])) + 2 * unsigned(d >= -999 && d <= 999)];
}

std::string instruction_text(const ZydisFormatter &fmt, const Image &image, std::uint32_t ip, const FunctionOp &op,
                             bool compact = false,bool repeated_call = false) {
    constexpr auto hints = ZYDIS_ATTRIB_HAS_BND | ZYDIS_ATTRIB_HAS_NOTRACK |
                           ZYDIS_ATTRIB_HAS_BRANCH_TAKEN | ZYDIS_ATTRIB_HAS_BRANCH_NOT_TAKEN;
    if (op.direct && op.ins.operand_count_visible == 1 && op.ins.raw.imm[0].is_relative && !(op.ins.attributes & hints)) {
        if (compact && (op.ins.mnemonic==ZYDIS_MNEMONIC_CALL || (op.ins.mnemonic==ZYDIS_MNEMONIC_JMP && !op.linked()))) {
            return std::string(ZydisMnemonicGetString(op.ins.mnemonic))+" "+
                   image.compact_callee(*op.direct,repeated_call);
        }
        auto text=std::string(ZydisMnemonicGetString(op.ins.mnemonic)) + " +0x" + hex_rva(*op.direct);
        // Compare the two compact representations with the same exit
        // evidence. The instruction-only view keeps the original branch.
        if (compact && op.exit_import) {
            const auto name=exit_import_label(image,op.exit_import);
            if (!name.empty()) text+=" -> "+name;
        }
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_CALL || op.ins.mnemonic==ZYDIS_MNEMONIC_JMP)
            if (const auto name=import_thunk_name(image,*op.direct); !name.empty()) text+=" -> "+name;
        return text;
    }
    return assembly_text(compact ? explain_formatter(op.ins) : fmt, image, ip, op,compact,repeated_call);
}

const Project *comments(const Image &image) {
    return image.project && image.project->has_comments() ? image.project.get() : nullptr;
}

NativeAnswer assembly_page(const ZydisFormatter &fmt, const Image &image, const FunctionCode &code, std::string scope,
                           std::size_t limit, std::size_t skip, bool operands, RecentFunction *recent, bool compact = false,
                           FunctionBody *point = nullptr,bool source_map=false) {
    NativeAnswer answer;
    answer.scope = "assembly" + scope;
    answer.resume_rva = code.resume_rva;
    const auto first = std::min(skip, code.ops.size());
    const auto count = std::min(limit, code.ops.size() - first);
    answer.limited = count < code.ops.size() - first;
    if (!count)
        return answer;
    if (!compact)
        answer.lines.reserve(count);
    auto it = code.ops.begin();
    // Session pages can seek in either direction. Remember one iterator per
    // 64 instructions so reading every page walks the map only once to index it.
    constexpr std::size_t stride = 64;
    if (recent && first >= stride) {
        auto &checkpoints = recent->assembly_checkpoints;
        if (checkpoints.empty())
            checkpoints.push_back(it);
        while (checkpoints.size() <= first / stride)
            checkpoints.push_back(std::next(checkpoints.back(), stride));
        it = std::next(checkpoints[first / stride], first % stride);
    } else {
        std::advance(it, first);
    }
    const auto *notes=compact ? comments(image) : nullptr;
    bool block = true;
    std::uint32_t after = 0;
    for (std::size_t n = 0; n < count; ++n, ++it) {
        const auto &[ip, op] = *it;
        std::string text;
        if (operands) {
            // Explain can choose an instruction listing for a vector-heavy
            // body. Keep a proven call signature there too. Do not fold
            // setup instructions into it or change the assembly command.
            const bool simple_call=op.ins.mnemonic==ZYDIS_MNEMONIC_CALL && op.direct && op.ins.length==5;
            const bool sysv_site=image.sysv_abi() && (op.ins.mnemonic==ZYDIS_MNEMONIC_CALL ||
                                                     op.ins.mnemonic==ZYDIS_MNEMONIC_JMP);
            if (compact && (simple_call || sysv_site)) {
                // A one-call explanation has no other rows in view.
                // Apply the same local evidence as the pseudo-C page.
                FocusedCall focus;
                std::string prior;
                if (point && simple_call) prior=focused_call_literals(image,code,*point,ip,ip,focus,true);
                const auto site=code.known_calls.find(ip);
                if (site!=code.known_calls.end() && site->second.observed &&
                    (site->second.sysv || (simple_call && site->second.count &&
                     (!site->second.incomplete || point) && !site->second.sequence_setup))) {
                    BodyRow call{ip,BodyRowKind::ForwardCall};
                    call.op=&op;
                    text=render_call_site(image,code,call,true,statement,update_expression,false,{},true,
                                          point ? &focus : nullptr);
                }
                if (!prior.empty()) {
                    if (text.empty()) text=instruction_text(fmt,image,ip,op,compact);
                    text+=prior;
                }
                if (focus.saved) answer.scope+="; assumes Win64 callee-save";
            }
            if (text.empty()) text=instruction_text(fmt,image,ip,op,compact);
        } else {
            FunctionOp visible;
            visible.direct = op.direct;
            const auto bytes = image.at(ip, true).first(op.ins.length);
            text = intel_decoder().read(bytes, visible.ins, visible.ops) ? instruction_text(fmt, image, ip, visible)
                                                                         : "(unformatted instruction)";
        }
        append_transfer(code.transfers,ip,text);
        if (!op.direct && op.ins.mnemonic==ZYDIS_MNEMONIC_JMP)
            if (const auto it=code.switches.find(ip);it!=code.switches.end())
                it->second.append_pointer_targets(text);
        if (op.no_return && op.ins.meta.category==ZYDIS_CATEGORY_CALL) text+=" ; noreturn";
        if (!compact || block || ip != after || op.incoming)
            answer.lines.push_back({ip, std::move(text)});
        else {
            answer.lines.back().text += '\n';
            auto &group=answer.lines.back().text;
            group+=text;
            if (notes) {
                if (auto note=notes->comment(ip);!note.empty()) group.append(" // ").append(note);
            }
        }
        if (source_map && compact) map_assembly_row(answer,ip);
        after = ip + op.ins.length;
        block = terminal(op) || op.ins.meta.category == ZYDIS_CATEGORY_COND_BR;
    }
    return answer;
}

// Up to two adjacent integer updates, optionally preceded by a move.
// Only the first instruction may load memory. Later inputs must retain
// their original value, and every step must have passed can_lift.
bool consumes_update(const Image &image,const BodyRow &row,decltype(FunctionCode::ops)::const_iterator it) {
    const auto &[ip,op]=*it;
    if ((row.kind!=BodyRowKind::Statement && row.kind!=BodyRowKind::Update) ||
        op.ins.operand_count_visible<2 || row.op->ins.operand_count_visible<2 ||
        op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || row.op->ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        row.op->ops[0].reg.value!=op.ops[0].reg.value ||
        full_register(op.ops[0].reg.value)==ZYDIS_REGISTER_RSP) return false;
    // The ordinary update expression returns a value only. A following
    // SETcc/ADC must still see the arithmetic flags from this instruction.
    if (!image.legacy_text && !image.is_macho() && op.ins.cpu_flags &&
        (op.live_flags_after&written_flags(*op.ins.cpu_flags))) return false;
    const auto first=row.op->ins.mnemonic,m=op.ins.mnemonic;
    if (first!=ZYDIS_MNEMONIC_MOV && op.ops[0].size<32) return false;
    // A two-instruction row carries the offset of its second note.
    // Do not extend it past a note or fold across a user label.
    if (image.project && (!image.project->label(ip).empty() ||
        (row.kind==BodyRowKind::Update && (!image.project->comment(ip).empty() ||
                                         !image.project->comment(std::prev(it)->first).empty())))) return false;
    if (row.kind==BodyRowKind::Statement) {
        if (row.rva+row.op->ins.length!=ip) return false;
    } else {
        const auto prev=std::prev(it);
        if (row.count!=2 || prev->first+row.op->ins.length!=ip || &prev->second!=row.op) return false;
        if (!update_seed(std::prev(prev)->second.ins.mnemonic)) return false;
    }
    if (!update_seed(first)) {
        if ((!compound_operator(first) && !integer_shift(first)) || first==m) return false;
        const auto &rhs=row.op->ops[1];
        if ((first==ZYDIS_MNEMONIC_XOR || first==ZYDIS_MNEMONIC_SUB) &&
            rhs.type==ZYDIS_OPERAND_TYPE_REGISTER && rhs.reg.value==op.ops[0].reg.value) return false;
    }
    if (m==ZYDIS_MNEMONIC_IMUL && op.ins.operand_count_visible==3)
        return op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[1].reg.value==op.ops[0].reg.value;
    if (op.ins.operand_count_visible!=2 || (!compound_operator(m) && !integer_shift(m))) return false;
    const auto &rhs=op.ops[1];
    return rhs.type==ZYDIS_OPERAND_TYPE_IMMEDIATE ||
           (rhs.type==ZYDIS_OPERAND_TYPE_REGISTER && full_register(rhs.reg.value)!=full_register(op.ops[0].reg.value));
}

bool uses_address(const ZydisDecodedOperand &operand, ZydisRegister reg) {
    return operand.type == ZYDIS_OPERAND_TYPE_MEMORY &&
           (full_register(operand.mem.base) == reg || full_register(operand.mem.index) == reg);
}

// A temporary is disposable only after a full overwrite, on this path,
// before a read. Limit the lookahead; an unproved case keeps both statements.
bool overwritten_before_read(decltype(FunctionCode::ops)::const_iterator it, decltype(FunctionCode::ops)::const_iterator end,
                             std::uint32_t ip, ZydisRegister reg) {
    for (unsigned n = 0; n < ir::replacement_window && it != end && it->first == ip; ++n, ++it) {
        const auto &op = it->second;
        const auto m = op.ins.mnemonic;
        if (op.ins.attributes & special_prefix)
            return false;
        ip += op.ins.length;
        if (m == ZYDIS_MNEMONIC_NOP)
            continue;
        if (m == ZYDIS_MNEMONIC_XOR || m == ZYDIS_MNEMONIC_SUB)
            return op.ops[0].type == ZYDIS_OPERAND_TYPE_REGISTER && op.ops[1].type == ZYDIS_OPERAND_TYPE_REGISTER &&
                   op.ops[0].reg.value == op.ops[1].reg.value && op.ops[0].size >= 32 &&
                   full_register(op.ops[0].reg.value) == reg;
        if (m != ZYDIS_MNEMONIC_MOV && m != ZYDIS_MNEMONIC_MOVZX && m != ZYDIS_MNEMONIC_MOVSX &&
            m != ZYDIS_MNEMONIC_MOVSXD && m != ZYDIS_MNEMONIC_LEA)
            return false;
        const auto &dst = op.ops[0], &src = op.ops[1];
        if (!integer_operand(dst) || !integer_operand(src) || uses_address(src, reg) || uses_address(dst, reg) ||
            (src.type == ZYDIS_OPERAND_TYPE_REGISTER && full_register(src.reg.value) == reg))
            return false;
        if (dst.type == ZYDIS_OPERAND_TYPE_REGISTER && full_register(dst.reg.value) == reg)
            return dst.size >= 32;
    }
    return false;
}

std::optional<BodyRowKind> folded_copy(const Image &image,const BodyRow &previous, OpIterator it, OpIterator end) {
    if (previous.kind != BodyRowKind::Statement)
        return {};
    const auto &first = *previous.op;
    const auto &[ip, op] = *it;
    if (previous.rva + first.ins.length != ip || op.ins.mnemonic != ZYDIS_MNEMONIC_MOV ||
        first.ins.mnemonic != ZYDIS_MNEMONIC_MOV || first.ops[0].type != ZYDIS_OPERAND_TYPE_REGISTER)
        return {};
    if (!image.legacy_text && display::memory_copy_to_self(first,op)) return {};
    const auto tmp = first.ops[0].reg.value;
    const auto full = full_register(tmp);
    // Writes to SP can affect how a fault unwinds before the consumer completes.
    if (full == ZYDIS_REGISTER_RSP)
        return {};
    const auto &dst = op.ops[0], &src = op.ops[1];
    if (first.ops[0].size == 64 && first.ops[1].type != ZYDIS_OPERAND_TYPE_IMMEDIATE &&
        dst.type == ZYDIS_OPERAND_TYPE_REGISTER && dst.size >= 32 && full_register(dst.reg.value) == full &&
        src.type == ZYDIS_OPERAND_TYPE_MEMORY && op.ins.address_width == 64 && src.mem.base == tmp &&
        full_register(src.mem.index) != full) {
        // A combined address would discard the named field or the
        // preceding load. Keep both instructions independently visible.
        if (op.names && !op.names->field.empty()) return {};
        return BodyRowKind::PointerLoad;
    }

    if (src.type != ZYDIS_OPERAND_TYPE_REGISTER || src.reg.value != tmp || uses_address(dst, full) ||
        (dst.type == ZYDIS_OPERAND_TYPE_REGISTER && full_register(dst.reg.value) == full))
        return {};
    if (overwritten_before_read(std::next(it), end, ip + op.ins.length, full))
        return BodyRowKind::Copy;
    return {};
}

// Run after call arguments, conditions and declared returns have taken
// their rows. A pair of ordinary statements can now lose an intermediate
// register even when its next overwrite is beyond a conditional branch.
void fold_transfers(const Image &image,const FunctionCode &code,FunctionBody &body) {
    if (code.fragment || code.overlap || !code.partial.empty()) return;
    auto &rows=body.rows;
    unsigned budget=64;
    bool changed=false;
    for (std::size_t i=1;i<rows.size() && budget;++i) {
        auto &a=rows[i-1],&b=rows[i];
        if (a.kind!=BodyRowKind::Statement || b.kind!=BodyRowKind::Statement ||
            a.region!=RegionForm::None || b.region!=RegionForm::None || a.indented!=b.indented ||
            b.op->incoming || a.rva+a.op->ins.length!=b.rva) continue;
        const auto &first=*a.op,&last=*b.op;
        if (!image.legacy_text && display::memory_copy_to_self(first,last)) continue;
        const auto load=first.ins.mnemonic,use=last.ins.mnemonic;
        if (first.ins.operand_count_visible!=2 || last.ins.operand_count_visible!=2 ||
            (load!=ZYDIS_MNEMONIC_MOV && load!=ZYDIS_MNEMONIC_LEA && !extending_move(load))) continue;
        const auto &tmp=first.ops[0],&dst=last.ops[0],&src=last.ops[1];
        if (tmp.type!=ZYDIS_OPERAND_TYPE_REGISTER || tmp.size<32 ||
            first.ops[1].type!=ZYDIS_OPERAND_TYPE_MEMORY) continue;
        const auto full=full_register(tmp.reg.value);
        if (full==ZYDIS_REGISTER_RSP || nonvolatile_gpr(full,image.sysv_abi())) continue;
        const bool store=dst.type==ZYDIS_OPERAND_TYPE_MEMORY;
        const bool copy=store && use==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                        src.reg.value==tmp.reg.value && !uses_address(dst,full);
        bool replaced=false;
        if (!copy) {
            // Dereference the loaded pointer exactly once. A named field
            // or local in the second instruction already explains its base.
            const unsigned index=store ? 0 : 1;
            if (load!=ZYDIS_MNEMONIC_MOV || tmp.size!=64 || last.ins.address_width!=64 ||
                (last.names && (!last.names->field.empty() || !last.names->inputs[index].empty())) ||
                last.object_inputs[index]) continue;
            const auto &cell=last.ops[index];
            if (cell.type!=ZYDIS_OPERAND_TYPE_MEMORY || cell.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
                cell.mem.base!=full || full_register(cell.mem.index)==full) continue;
            if (store) {
                if (use!=ZYDIS_MNEMONIC_MOV ||
                    (src.type==ZYDIS_OPERAND_TYPE_REGISTER && full_register(src.reg.value)==full)) continue;
            } else {
                if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || dst.size<32 ||
                    full_register(dst.reg.value)==ZYDIS_REGISTER_RSP ||
                    (use!=ZYDIS_MNEMONIC_MOV && !extending_move(use))) continue;
                replaced=full_register(dst.reg.value)==full;
            }
        }
        if (image.project && (!image.project->comment(b.rva).empty() || !image.project->label(b.rva).empty()))
            continue;
        if (!replaced) {
            --budget;
            if (!dead_from(image,code,b.rva+last.ins.length,full)) continue;
        }
        a.kind=copy ? BodyRowKind::Copy : BodyRowKind::PointerLoad;
        a.op=b.op;
        b.count=0;
        changed=true;
        ++i;
    }
    if (changed) std::erase_if(rows,[](const BodyRow &r){return !r.count;});
}

// Compress only contiguous numbered registers, in their original stack order.
std::string stack_list(std::span<const ZydisRegister> registers,bool push,bool compact) {
    std::string text=push ? "push" : "pop";
    text+=compact ? " " : "(";
    for (std::size_t i=0;i<registers.size();) {
        if (i) text+=compact ? "," : ", ";
        const auto first=registers[i++];
        text+=reg(first);
        if (!compact || i+1>=registers.size() || first<ZYDIS_REGISTER_R8 || first>ZYDIS_REGISTER_R15) continue;
        const int step=registers[i]-first;
        if (step!=1 && step!=-1) continue;
        auto end=i;
        while (end<registers.size() && registers[end]>=ZYDIS_REGISTER_R8 &&
               registers[end]<=ZYDIS_REGISTER_R15 && registers[end]-registers[end-1]==step)
            ++end;
        if (end-i>=2) {
            text+=".."+reg(registers[end-1]);
            i=end;
        }
    }
    return compact ? text : text+");";
}

std::string stack_text(const FunctionCode &code,const BodyRow &row,bool compact) {
    auto it=code.ops.find(row.rva);
    std::array<ZydisRegister,16> regs;
    for (unsigned i=0;i<row.count;++i,++it) regs[i]=it->second.ops[0].reg.value;
    return stack_list(std::span(regs).first(row.count),row.op->ins.mnemonic==ZYDIS_MNEMONIC_PUSH,compact);
}

// A source register can disappear from an update only if its exact value is
// consumed once and its enclosing register is overwritten before the next read.
bool disposable_source(const FunctionCode &code, const BodyRow &a, const BodyRow &b) {
    if (a.kind != BodyRowKind::Statement || b.kind != BodyRowKind::Statement ||
        a.op->ins.mnemonic != ZYDIS_MNEMONIC_MOV || b.op->ins.operand_count_visible != 2 ||
        !compound_operator(b.op->ins.mnemonic) ||
        a.rva + a.op->ins.length != b.rva || b.op->incoming || a.indented != b.indented)
        return false;
    const auto &tmp = a.op->ops[0], &dst = b.op->ops[0], &src = b.op->ops[1];
    if (tmp.type != ZYDIS_OPERAND_TYPE_REGISTER || dst.type != ZYDIS_OPERAND_TYPE_REGISTER ||
        src.type != ZYDIS_OPERAND_TYPE_REGISTER || tmp.reg.value != src.reg.value || tmp.size != dst.size)
        return false;
    const auto full = full_register(tmp.reg.value);
    const auto after = b.rva + b.op->ins.length;
    return full != ZYDIS_REGISTER_RSP && full != full_register(dst.reg.value) &&
           overwritten_before_read(code.ops.lower_bound(after), code.ops.end(), after, full);
}

// The endpoints describe a sequence of adjacent, equal-width accesses.
// Restrict integer moves to stores so no load can change the address base.
int range_operand(const BodyRow &row) {
    if ((row.kind != BodyRowKind::Assembly && row.kind != BodyRowKind::Statement && row.kind!=BodyRowKind::Vector) ||
        row.op->ins.operand_count_visible != 2 || row.op->ins.address_width != 64)
        return -1;
    const auto &op = *row.op;
    const int index = op.ops[0].type == ZYDIS_OPERAND_TYPE_MEMORY ? 0 : 1;
    const auto &mem = op.ops[index], &other = op.ops[1 - index];
    // A compact interval cannot describe separate named local variables.
    if (op.names && !op.names->address_base && !op.names->inputs[index].empty()) return -1;
    if (mem.type!=ZYDIS_OPERAND_TYPE_MEMORY || mem.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
        mem.mem.base<ZYDIS_REGISTER_RAX || mem.mem.base>ZYDIS_REGISTER_R15 ||
        mem.mem.index!=ZYDIS_REGISTER_NONE || (mem.mem.segment!=ZYDIS_REGISTER_SS && mem.mem.segment!=ZYDIS_REGISTER_DS) ||
        (op.ins.attributes & special_prefix)) return -1;
    if (row.kind==BodyRowKind::Statement)
        return op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && index==0 ? 0 : -1;
    switch (op.ins.mnemonic) {
    case ZYDIS_MNEMONIC_MOVAPS: case ZYDIS_MNEMONIC_MOVUPS: case ZYDIS_MNEMONIC_MOVAPD:
    case ZYDIS_MNEMONIC_MOVUPD: case ZYDIS_MNEMONIC_MOVDQA: case ZYDIS_MNEMONIC_MOVDQU:
    case ZYDIS_MNEMONIC_VMOVAPS: case ZYDIS_MNEMONIC_VMOVUPS: case ZYDIS_MNEMONIC_VMOVAPD:
    case ZYDIS_MNEMONIC_VMOVUPD: case ZYDIS_MNEMONIC_VMOVDQA: case ZYDIS_MNEMONIC_VMOVDQU:
        break;
    default:
        return -1;
    }
    if (op.ins.encoding != ZYDIS_INSTRUCTION_ENCODING_LEGACY && op.ins.encoding != ZYDIS_INSTRUCTION_ENCODING_VEX)
        return -1;
    if (other.type != ZYDIS_OPERAND_TYPE_REGISTER || mem.size != other.size ||
        (other.size != 128 && other.size != 256))
        return -1;
    return index;
}

bool follows(const BodyRow &prev,const BodyRow &row) {
    return row.kind==prev.kind && !row.op->incoming && row.indented==prev.indented &&
           prev.rva+prev.op->ins.length==row.rva && row.op->ins.mnemonic==prev.op->ins.mnemonic;
}

std::size_t move_run(std::span<const BodyRow> rows, int m) {
    const auto &first = *rows.front().op;
    const auto &mem = first.ops[m];
    const auto &source = first.ops[1-m];
    int reg_step = 0, offset_step = 0;
    std::size_t n = 1;
    for (; n < rows.size(); ++n) {
        const auto &prev = rows[n - 1], &row = rows[n];
        if (!follows(prev,row) || range_operand(row)!=m)
            break;
        const auto &op = *row.op;
        const auto &v=op.ops[1-m];
        if (op.ops[m].size != mem.size || op.ops[m].mem.base != mem.mem.base || v.type!=source.type ||
            (v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && v.imm.value.u!=source.imm.value.u))
            break;
        const int dr = v.type==ZYDIS_OPERAND_TYPE_REGISTER ? int(v.reg.value)-int(prev.op->ops[1-m].reg.value) : 0;
        const auto delta = op.ops[m].mem.disp.value - prev.op->ops[m].mem.disp.value;
        if (n == 1) {
            const bool vector_step=mem.size>=128 && (dr==1 || dr==-1);
            if ((!vector_step && (dr || m!=0)) || (delta != mem.size / 8 && delta != -int(mem.size / 8)))
                break;
            reg_step = dr;
            offset_step = static_cast<int>(delta);
        } else if (dr != reg_step || delta != offset_step)
            break;
    }
    return !reg_step && n<3 ? 1 : n;
}

// Keep every rounding and overflow step. A repeat denotes execution in
// order, including updates whose source is also their destination.
std::size_t update_run(std::span<const BodyRow> rows) {
    const auto &first=*rows.front().op;
    const auto m=first.ins.mnemonic;
    const bool unary=m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC;
    if (first.ins.operand_count_visible!=(unary ? 1 : 2) ||
        !(unary || compound_operator(m) || scalar_update(m)) ||
        first.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return 1;
    std::size_t n=1;
    for (;n<rows.size() && follows(rows[n-1],rows[n]);++n) {
        const auto &op=*rows[n].op;
        if (op.ins.operand_count_visible!=first.ins.operand_count_visible ||
            op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.ops[0].reg.value!=first.ops[0].reg.value) break;
        if (unary) continue;
        const auto &a=first.ops[1],&b=op.ops[1];
        if (a.type!=b.type) break;
        if (a.type==ZYDIS_OPERAND_TYPE_REGISTER && a.reg.value==b.reg.value) continue;
        if (a.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && a.imm.value.u==b.imm.value.u) continue;
        break;
    }
    return n<3 ? 1 : n;
}

// Compute repetition in display order before pagination. A collision
// just prints the full name again. Keep imports and direct calls apart.
struct RepeatedCalls {
    std::array<std::uint32_t,64> targets{};
    std::array<std::uint32_t,32> imports{};
    void mark(const Image &image,const FunctionCode &code,BodyRow &row) {
        if (!row.op || row.op->ins.mnemonic!=ZYDIS_MNEMONIC_CALL) return;
        row.repeated_call=false;
        if (row.op->direct) {
            const auto target=*row.op->direct;
            auto &seen=targets[(target>>3)%targets.size()];
            row.repeated_call=target && seen==target;
            seen=target;
        } else if (!image.symbols && row.op->ins.operand_count_visible==1 &&
                   row.op->ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                   row.op->ops[0].mem.base==ZYDIS_REGISTER_RIP) {
            // Compare actual slots, not potentially ambiguous DLL names.
            // A setup row is anchored at its first assignment.
            const auto ip=row.kind==BodyRowKind::CallSetup ?
                std::next(code.ops.find(row.rva),row.count)->first : row.rva;
            if (auto slot=xref::static_address(image,ip,row.op->ins,row.op->ops[0])) {
                auto &seen=imports[(*slot>>3)%imports.size()];
                row.repeated_call=*slot && seen==*slot;
                seen=*slot;
            }
        }
    }
};

void index_compact_rows(const Image &image,const FunctionCode &code,FunctionBody &body) {
    RepeatedCalls calls;
    body.has_short_assembly=false;
    for (std::size_t i = 0; i < body.rows.size();) {
        auto &row=body.rows[i];
        body.has_short_assembly|=row.short_assembly();
        calls.mark(image,code,row);
        if (i + 1 < body.rows.size() && (disposable_source(code,row,body.rows[i+1]) ||
                                        vector_pair(image,code,row,body.rows[i+1])))
            row.compact_count = 2;
        else if (const int m = range_operand(row); m >= 0)
            row.compact_count = static_cast<std::uint16_t>(move_run(std::span(body.rows).subspan(i), m));
        else if (row.kind==BodyRowKind::Statement)
            row.compact_count = static_cast<std::uint16_t>(update_run(std::span(body.rows).subspan(i)));
        if (row.compact_count > 1 && body.compact_rows.empty()) {
            body.compact_rows.reserve(body.rows.size());
            for (std::size_t j = 0; j < i; ++j)
                body.compact_rows.push_back(j);
        }
        if (row.compact_count > 1 || !body.compact_rows.empty())
            body.compact_rows.push_back(i);
        i += row.compact_count;
    }
}

// Check each distinct helper once per function, within the same budget
// as the local paths. Only a direct call can return surviving bits to the
// current function. A tail must overwrite them all before any use.
bool helper_flags(CallFlags &proof,const FunctionCode &code,const FunctionOp &op,ZyanU32 &bits) {
    if (!op.direct || !code.bound || code.inferred || (op.ins.attributes&special_prefix) ||
        (*op.direct>=code.ops.begin()->first && *op.direct<*code.bound)) return false;
    auto [it,fresh]=proof.cache.try_emplace(*op.direct,FlagAccess{tracked_flags,0});
    if (fresh && proof.remaining) {
        const auto home=proof.image.function_home(*op.direct);
        if (!home || home->first==*op.direct)
            it->second=proof.inspect(*op.direct,{},home ? home->second : 0,true);
    }
    const auto effect=it->second;
    if (effect.read&bits) return false;
    bits&=~effect.overwritten;
    return !bits || op.ins.mnemonic==ZYDIS_MNEMONIC_CALL;
}

// A call or tail transfer with unknown flag inputs can keep a store
// live. The full view keeps its opcode. In the compact view keep the
// exact update (SUB stays -=, never DEC) together with the branch on
// its result. Do not hide any additional local observer of these flags.
bool flags_escape(const FunctionCode &code,decltype(FunctionCode::ops)::const_iterator it,
                  ZyanU32 bits,unsigned &budget,const Image *imports,CallFlags *proof=nullptr,unsigned span=20) {
    for (unsigned n=0;n<span && budget && it!=code.ops.end();++n) {
        --budget;
        const auto &[ip,op]=*it;
        const auto &ins=op.ins;
        if (ins.mnemonic==ZYDIS_MNEMONIC_RET) return ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR;
        if (ins.mnemonic==ZYDIS_MNEMONIC_JMP && (ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR ||
            (proof && op.destination && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_SHORT))) {
            if (!op.destination)
                return !op.remote_label && (!imports || (proof && helper_flags(*proof,code,op,bits)));
            if (!op.direct) return false;
            it=code.ops.find(*op.direct);
            continue;
        }
        if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
            if (op.linked() || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return false;
            // For a plain comparison, keep the opcode across unknown
            // calls and helpers that could take private flag arguments.
            if (imports) {
                if (ins.operand_count_visible!=1) return false;
                const bool named=imports->sysv_abi() ?
                    (op.direct ? !import_thunk_name(*imports,*op.direct).empty() :
                                 !import_target(*imports,ip,ins,op.ops[0],false,false).empty()) :
                    (op.direct ? ordinary_import_thunk(*imports,*op.direct) :
                                 ordinary_import_transfer(*imports,ip,ins,op.ops[0]));
                if (!named && (!proof || !helper_flags(*proof,code,op,bits))) return false;
                if (named && !(op.live_flags_after&bits)) return true;
            }
            if (op.no_return) return true;
        } else {
            const auto flags=flag_access(ins,op.ops);
            if (flags.read&bits) return false;
            bits&=~flags.overwritten;
            if (terminal(op) || (!proof && ins.meta.category==ZYDIS_CATEGORY_COND_BR)) return false;
        }
        if (proof ? !bits : !(op.live_flags_after&bits)) return true;
        // A partial writer may supply the next branch's predicate while
        // preserving carry. Check both continuations for a later reader.
        if (ins.meta.category==ZYDIS_CATEGORY_COND_BR && !op.exit_import && (!op.direct || !op.destination ||
            !flags_escape(code,code.ops.find(*op.direct),bits,budget,imports,proof,span-n-1))) return false;
        ++it;
        if (it==code.ops.end() || it->first!=std::uint64_t(ip)+ins.length) return false;
    }
    return false;
}

// A private helper can read flags or pass them back to the caller.
// Both paths must account for every bit, including an observer of AF
// after a logical operation. Never elide a memory comparison and repeat
// its load on another path.
bool comparison_dies(const FunctionCode &code,OpIterator branch,CallFlags &proof) {
    const auto &[ip,test]=*branch;
    const auto &[before,writer]=*std::prev(branch);
    if (!proof.remaining || test.non_branch_entry || (!test.destination && !test.exit_import) ||
        writer.folded || code.transfers.contains(before) || code.transfers.contains(ip) ||
        !branch_comparison(writer,test.ins.mnemonic)) return false;
    const auto next=std::next(branch);
    if (next==code.ops.end() || ip+test.ins.length!=next->first) return false;
    const auto bits=written_flags(*writer.ins.cpu_flags);
    const auto safe=[&](auto it) {
        return flags_escape(code,it,bits,proof.remaining,&proof.image,&proof,48);
    };
    return safe(next) && (test.exit_import || safe(code.ops.find(*test.direct)));
}

// A call or tail transfer can make a flag look live. Follow only its
// contiguous successor and keep explicit observers of undefined bits.
bool flags_unused_after(const FunctionCode &code,decltype(FunctionCode::ops)::const_iterator it,
                        ZyanU32 bits,CallFlags &proof) {
    const auto live=it->second.live_flags_after&bits;
    if (!live) return true;
    if (!proof.remaining || (live&~arithmetic_flags)) return false;
    const auto next=std::next(it);
    return next!=code.ops.end() && next->first==it->first+it->second.ins.length &&
           flags_escape(code,next,bits,proof.remaining,&proof.image,&proof);
}

bool preserves_comparison(const FunctionOp &op) {
    if (flag_transfer(op)) return true;
    // SETcc and CMOV read the same flags. Keep the comparison in place
    // and invalidate every alias of a potential register destination.
    const auto &ins=op.ins;
    return ((ins.meta.category==ZYDIS_CATEGORY_SETCC && ins.operand_count_visible==1) ||
            (ins.meta.category==ZYDIS_CATEGORY_CMOV && ins.operand_count_visible==2)) &&
           ins.cpu_flags && !written_flags(*ins.cpu_flags);
}

// A comparison can feed several consecutive decisions, with independent
// moves scheduled between them. Recover its operands only on a unique
// fallthrough path. A write to any alias invalidates the register, and a
// second memory read would observe a potentially different value.
std::string earlier_comparison(const Image &image,const FunctionCode &code,
                               decltype(FunctionCode::ops)::const_iterator branch,ZydisMnemonic j) {
    if (image.project || code.fragment || code.overlap || code.windowed || !code.guard_entries_known()) return {};
    ZydisRegister changed[6];
    unsigned count=0;
    for (unsigned n=0;n<=std::size(changed) && branch!=code.ops.begin();++n) {
        if (branch->second.incoming || branch->second.non_branch_entry) break;
        const auto next=branch->first;
        const auto &[ip,op]=*--branch;
        if (ip+op.ins.length!=next || (op.ins.attributes&special_prefix) || code.transfers.contains(ip)) break;
        const auto m=op.ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST) {
            const auto &a=op.ops[0],&b=op.ops[1];
            if (a.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                (b.type!=ZYDIS_OPERAND_TYPE_REGISTER && b.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) ||
                !comparison_supported(op,j)) break;
            for (unsigned k=0;k<count;++k) {
                if (full_register(a.reg.value)==changed[k] ||
                    (b.type==ZYDIS_OPERAND_TYPE_REGISTER && full_register(b.reg.value)==changed[k])) return {};
            }
            return predicate(image,branch,j,true);
        }
        if (op.direct && flags_test(m)) continue;
        if (n==std::size(changed) || !preserves_comparison(op)) break;
        if (xmm_operand(op.ops[0])) continue;
        if (op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto r=full_register(op.ops[0].reg.value);
            if (r<ZYDIS_REGISTER_RAX || r>ZYDIS_REGISTER_R15) break;
            changed[count++]=r;
        } else if (op.ops[0].type!=ZYDIS_OPERAND_TYPE_MEMORY) break;
    }
    return {};
}

bool compact_flag_test(const Image &image,const FunctionCode &code,const BodyRow &store,
                       const BodyRow &test,const BodyRow *second,CallFlags &proof,bool delayed,bool capture) {
    auto &budget=proof.remaining;
    if (!test.conditional() || test.op->incoming || !test.op->direct || (!test.op->destination && !test.op->exit_import) ||
        test.op->comparisons || test.op->compare_back || (test.op->ins.attributes&special_prefix) ||
        test.op->pair!=FunctionOp::Single ||
        test.region==RegionForm::While || test.region==RegionForm::WhileTaken ||
        (!delayed && (store.indented!=test.indented || store.rva+store.op->ins.length!=test.rva)) ||
        !store.op->ins.cpu_flags ||
        code.overlap || code.fragment || code.windowed ||
        !code.guard_entries_known() ||
        code.transfers.contains(store.rva) || code.transfers.contains(test.rva) ||
        (image.project && !image.project->label(test.rva).empty())) return false;
    const auto &writer=*store.op;
    const auto j=test.op->ins.mnemonic;
    if (delayed && result_sets_zero_sign(writer.ins,writer.ops)) {
        // Only the zero/sign branch observes the update. Keep the exact
        // opcode if carry survives a partial writer or a later user exists.
        return !(test.op->live_flags_after&tracked_flags) && can_lift(writer,true) &&
            (j==ZYDIS_MNEMONIC_JZ || j==ZYDIS_MNEMONIC_JNZ || j==ZYDIS_MNEMONIC_JS || j==ZYDIS_MNEMONIC_JNS);
    }
    const bool fp=scalar_compare_width(writer.ins.mnemonic)!=0;
    const bool compare=store.kind==BodyRowKind::ShortAssembly || fp;
    if (compare) {
        if (image.project || test.compact_label || test.op->tests_result ||
            (writer.ins.attributes&special_prefix) || !branch_comparison(writer,j)) return false;
    } else if (delayed || !memory_test(writer,j)) return false;
    const auto written=written_flags(*writer.ins.cpu_flags);
    const auto live=test.op->live_flags_after & written;
    if (delayed && !live) return true;
    // When the flag proof crosses a helper, sink only a pure register
    // comparison with stable inputs. Keep memory snapshots in place.
    if (delayed && !fp && (capture || writer.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                           writer.ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY)) return false;
    if (!live || !budget) return false;
    const auto branch=code.ops.find(test.rva);
    if (branch==code.ops.end() || &branch->second!=test.op) return false;
    const auto next=std::next(branch);
    // Function-local liveness treats unknown tails as readers of defined
    // bits only. Follow all writes through to the helper here. For example
    // a TEST on one arm can leave AF undefined before a helper's LAHF.
    const auto bits=compare ? written : live;
    const auto imports=compare ? &image : nullptr;
    auto *helpers=compare ? &proof : nullptr;
    if (next==code.ops.end() || test.rva+test.op->ins.length!=next->first) return false;
    // A one-byte inline breakpoint and the untaken arm rejoin at
    // the same instruction on resumption. Keep every possible later
    // flag reader visible and never move code across the breakpoint.
    if (compare && test.op->inline_guard && next->second.ins.mnemonic==ZYDIS_MNEMONIC_INT3 &&
        next->first+1==*test.op->direct)
        return flags_escape(code,code.ops.find(*test.op->direct),bits,budget,imports,helpers);
    auto fall=next;
    if (compare && !fp && second && second->kind==BodyRowKind::Condition && second->op==&next->second &&
        second->rva==next->first && !second->compact_label && !second->op->comparisons &&
        !second->op->compare_back && second->op->direct && second->op->destination &&
        !(second->op->ins.attributes&special_prefix)) {
        // The second decision will spell out the same register comparison.
        // Its two exits and the first taken edge must all drop the flags.
        const auto other=second->op->ins.mnemonic;
        if (!flags_test(other) || !comparison_supported(writer,opposite(other)) ||
            earlier_comparison(image,code,next,other).empty()) return false;
        ++fall;
        if (fall==code.ops.end() || next->first+next->second.ins.length!=fall->first ||
            !flags_escape(code,code.ops.find(*second->op->direct),bits,budget,imports,helpers)) return false;
    }
    return flags_escape(code,fall,bits,budget,imports,helpers) &&
           (test.op->exit_import || flags_escape(code,code.ops.find(*test.op->direct),bits,budget,imports,helpers));
}

// Each assignment to cond has exactly one use on the same straight-line
// path, with no other flag writer or incoming edge before that use.
// Avoid shadowing a name supplied by type information.
bool condition_name_available(const FunctionCode &code) {
    if (code.automatic_types && code.automatic_types->description().find("cond")!=std::string_view::npos)
        return false;
    for (const auto &[ip,names]:code.operand_names) {
        if (names.field.find("cond")!=std::string::npos) return false;
        for (const auto &name:names.inputs) if (name.find("cond")!=std::string::npos) return false;
    }
    return true;
}

// Store the positive FP relation or the tested bits. Invert the use
// when the selected branch also accepts unordered or zero.
ZydisMnemonic captured_test(ZydisMnemonic j) {
    return j==ZYDIS_MNEMONIC_JB || j==ZYDIS_MNEMONIC_JBE || j==ZYDIS_MNEMONIC_JZ ||
           j==ZYDIS_MNEMONIC_JNP ? opposite(j) : j;
}

struct FlagSpan {
    unsigned distance=0;
    bool capture=false;
    ZydisMnemonic select=ZYDIS_MNEMONIC_INVALID;
};

// A memory CMOV reads its source unconditionally. Only a register
// source can become an arm of a lazy conditional expression.
ZydisMnemonic flag_select(const FunctionOp &op) {
    const auto &ins=op.ins;
    if (!((ins.meta.category==ZYDIS_CATEGORY_SETCC && ins.operand_count_visible==1) ||
          (ins.meta.category==ZYDIS_CATEGORY_CMOV && ins.operand_count_visible==2 &&
           op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER))) return ZYDIS_MNEMONIC_INVALID;
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_SETP: case ZYDIS_MNEMONIC_CMOVP: return ZYDIS_MNEMONIC_JP;
    case ZYDIS_MNEMONIC_SETNP: case ZYDIS_MNEMONIC_CMOVNP: return ZYDIS_MNEMONIC_JNP;
    default: return branch_for_select(ins.mnemonic);
    }
}

// Only independent register transfers may move before a load or an FP
// comparison. For another memory access, a floating operation or a changed
// input, capture the decision at the original comparison instead.
FlagSpan flag_span(const Image &image,const FunctionCode &code,FunctionBody &body,
                   std::size_t pos,std::size_t size,CallFlags &proof) {
    const auto at=[&](std::size_t i)->const BodyRow& {
        return body.compact_at(body.compact_rows.empty() ? i : body.compact_rows[i]);
    };
    if (at(pos+1).conditional()) return {1};
    const auto &first=at(pos);
    const auto &writer=*first.op;
    const auto &ins=writer.ins;
    if (!ins.cpu_flags || (ins.attributes&special_prefix) || writer.loop_head ||
        writer.non_branch_entry || image.project || code.windowed || code.fragment ||
        code.overlap || !code.guard_entries_known() ||
        first.count!=1 || first.compact_count!=1 || code.transfers.contains(first.rva)) return {};
    const bool result=result_sets_zero_sign(ins,writer.ops);
    if (!result && !scalar_compare_width(ins.mnemonic) &&
        ins.mnemonic!=ZYDIS_MNEMONIC_CMP && ins.mnemonic!=ZYDIS_MNEMONIC_TEST) return {};
    // An edge to the writer still traverses the entire span. A visible
    // label must stay at that PC, even if all inputs remain unchanged.
    bool capture=!result && first.compact_label;
    auto it=code.ops.find(first.rva);
    if (it==code.ops.end() || &it->second!=&writer) return {};
    for (unsigned n=1;n<=7 && pos+n<size;++n) {
        const auto &row=at(pos+n);
        const auto ip=it->first+it->second.ins.length;
        if (++it==code.ops.end() || it->first!=ip || row.rva!=ip || row.op!=&it->second ||
            row.count!=1 || row.compact_count!=1 || row.compact_label ||
            code.transfers.contains(ip)) return {};
        const auto &op=*row.op;
        if (op.incoming || op.non_branch_entry || op.loop_head || (op.ins.attributes&special_prefix)) return {};
        const auto m=op.ins.mnemonic;
        if (row.conditional()) {
            // A straight-line do/while can replace its induction register
            // before the back edge. The body has no bypass of this capture.
            const bool latch=op.loop_latch && (row.region==RegionForm::None || row.region==RegionForm::Latch);
            if (!latch && (op.loop_latch || row.region==RegionForm::Latch || row.region==RegionForm::LatchUnless)) return {};
            if (row.region==RegionForm::ElseIf || first.indented!=row.indented+unsigned(latch)) return {};
            if (capture && !latch && ins.mnemonic==ZYDIS_MNEMONIC_CMP &&
                writer.ops[0].type!=ZYDIS_OPERAND_TYPE_MEMORY && writer.ops[1].type!=ZYDIS_OPERAND_TYPE_MEMORY) return {};
            return {n,capture};
        }
        if (first.indented!=row.indented || row.compact_exit() || row.region!=RegionForm::None) return {};
        if (!result && row.kind==BodyRowKind::Assembly && !first.compact_label) {
            const auto j=flag_select(op);
            if (j!=ZYDIS_MNEMONIC_INVALID && branch_comparison(writer,j) &&
                flags_unused_after(code,it,written_flags(*ins.cpu_flags),proof)) return {n,n>1 && capture,j};
        }
        if (op.ins.cpu_flags && (op.ins.cpu_flags->tested || written_flags(*op.ins.cpu_flags))) return {};
        // An explicit SIMD operation can write a GPR too. Check every
        // written register before testing an earlier arithmetic result.
        const bool move=flag_transfer(op);
        if (!move && (op.ins.operand_count_visible<2 || !visible_data(op.ins) ||
                      !(xmm_operand(op.ops[0]) || xmm_operand(op.ops[1])))) return {};
        if (result) {
            for (unsigned k=0;k<op.ins.operand_count_visible;++k) {
                const auto &v=op.ops[k];
                if ((v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) && v.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    full_register(v.reg.value)==full_register(writer.ops[0].reg.value)) return {};
            }
            continue;
        }
        const auto &dst=op.ops[0];
        if (!move || dst.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            (m!=ZYDIS_MNEMONIC_LEA && op.ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY)) capture=true;
        if (capture) continue;
        const auto r=full_register(dst.reg.value);
        if (r==ZYDIS_REGISTER_NONE) return {};
        for (unsigned k=0;k<2;++k) {
            const auto &v=writer.ops[k];
            // MOVSXD rax,eax still leaves the compared EAX intact. An
            // address, wider register or high-byte source is not a match.
            const auto &src=op.ops[1];
            if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                extending_move(m) && src.size>=16 && v.reg.value==src.reg.value) continue;
            if (uses_address(v,r) || (v.type==ZYDIS_OPERAND_TYPE_REGISTER && full_register(v.reg.value)==r))
                capture=true;
        }
    }
    return {};
}

bool half_candidate(const BodyRow &row) {
    return row.kind==BodyRowKind::Update && (row.count==2 || row.count==3) && row.op &&
           row.op->ins.mnemonic==ZYDIS_MNEMONIC_ADD && row.op->ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER;
}

// MOV t,x; SHR t,w-1; ADD t,x; SAR t,1 implements signed x/2.
// The bias is one only for negative x. Adding it cannot overflow, and
// the arithmetic shift now rounds toward zero, including at INT_MIN.
// Only t is written. Retain its exact destination width and any final
// wrapping arithmetic in the second update.
std::string half_update(const Image &image,const FunctionCode &code,const BodyRow &first,const BodyRow &last) {
    using Kind=BodyRowKind;
    if (!half_candidate(first) || !last.op || first.compact_count!=1 || last.compact_count!=1 ||
        first.indented!=last.indented || first.region!=RegionForm::None || last.region!=RegionForm::None ||
        first.compact_label || last.compact_label || first.compact_exit() || last.compact_exit() ||
        !((last.kind==Kind::Statement && last.count==1) || (last.kind==Kind::Update && last.count==2))) return {};
    const auto &dst=first.op->ops[0],&x=first.op->ops[1];
    if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || (dst.size!=32 && dst.size!=64) ||
        x.size!=dst.size || x.reg.value==dst.reg.value || full_register(dst.reg.value)==ZYDIS_REGISTER_RSP)
        return {};
    auto it=code.ops.find(first.rva);
    if (it==code.ops.end()) return {};
    const bool seeded=first.count==3;
    std::uint64_t ip=first.rva;
    if (seeded) {
        ip+=it->second.ins.length;
        ++it;
    }
    auto prior=it;
    const FunctionOp *ops[4]{};
    for (unsigned i=0;i<2u+last.count;++i,++it) {
        if (it==code.ops.end() || it->first!=ip || (i==2 && ip!=last.rva)) return {};
        const auto &op=it->second;
        if (op.ins.operand_count_visible!=2 || (op.ins.attributes&special_prefix) ||
            op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.ops[0].reg.value!=dst.reg.value ||
            op.incoming || op.non_branch_entry || (op.live_flags_after&tracked_flags)) return {};
        ops[i]=&op;
        ip+=op.ins.length;
    }
    const auto &sign=ops[0]->ops[1],&shift=ops[2]->ops[1];
    if (ops[1]!=first.op || ops[1+last.count]!=last.op || ops[0]->ins.mnemonic!=ZYDIS_MNEMONIC_SHR ||
        ops[2]->ins.mnemonic!=ZYDIS_MNEMONIC_SAR || sign.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
        sign.imm.value.u!=dst.size-1u || shift.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || shift.imm.value.u!=1)
        return {};

    // A scheduler can separate the original copy from the shift by
    // independent transfers. In this case leave the copy and the transfers
    // in place and require every path to retain both register values.
    std::string input;
    for (unsigned n=0;n<4 && prior!=code.ops.begin();++n) {
        const auto after=prior->first;
        const auto &[at,op]=*--prior;
        if (std::uint64_t(at)+op.ins.length!=after || op.ins.operand_count_visible!=2 ||
            (op.ins.attributes&special_prefix) || !update_seed(op.ins.mnemonic) ||
            op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return {};
        const auto reg_out=op.ops[0].reg.value;
        if (reg_out==dst.reg.value) {
            if (op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || op.ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                op.ops[1].reg.value!=x.reg.value) return {};
            input=seeded ? value(image,at,op,op.ops[1]) : reg(dst.reg.value);
            break;
        }
        if (seeded || op.incoming || op.non_branch_entry || full_register(reg_out)==full_register(dst.reg.value) ||
            full_register(reg_out)==full_register(x.reg.value)) return {};
    }
    if (input.empty()) return {};
    const auto bits=std::to_string(dst.size);
    auto half="i"+bits+"("+input+")/2";
    if (last.count==1) return half;
    const auto &op=*last.op;
    if (!compound_operator(op.ins.mnemonic) && !integer_shift(op.ins.mnemonic)) return {};
    const auto &arg=op.ops[1];
    if (arg.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE &&
        (arg.type!=ZYDIS_OPERAND_TYPE_REGISTER || arg.reg.value==dst.reg.value)) return {};
    return update_value(image,last.rva+ops[2]->ins.length,op,true,"u"+bits+"("+half+")",nullptr,UpdatePart::First);
}

bool choice_zero(const FunctionOp &op) {
    return (op.ins.mnemonic==ZYDIS_MNEMONIC_XOR || op.ins.mnemonic==ZYDIS_MNEMONIC_SUB) &&
           op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[1].reg.value==op.ops[0].reg.value &&
           !(op.live_flags_after&tracked_flags);
}

// Both arms must replace the whole register. A 32-bit GPR write also
// clears the upper half, so it can share a destination with a 64-bit write.
ZydisRegister choice_register(const FunctionOp &left,const FunctionOp &right) {
    const auto simple=[](const FunctionOp &op) {
        return op.ins.operand_count_visible==2 && !(op.ins.attributes&special_prefix) &&
               op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && (op.ops[0].size==32 || op.ops[0].size==64) &&
               (update_seed(op.ins.mnemonic) || choice_zero(op));
    };
    if (!simple(left) || !simple(right)) return ZYDIS_REGISTER_NONE;
    const auto &a=left.ops[0],&b=right.ops[0];
    const auto dst=full_register(a.reg.value);
    if (dst<ZYDIS_REGISTER_RAX || dst>ZYDIS_REGISTER_R15 || dst==ZYDIS_REGISTER_RSP ||
        dst!=full_register(b.reg.value)) return ZYDIS_REGISTER_NONE;
    return a.reg.value==b.reg.value ? a.reg.value : dst;
}

std::string choice_input(const Image &image,std::uint32_t ip,const FunctionOp &op,ZydisRegister dst,bool infer) {
    const auto m=op.ins.mnemonic;
    if (!update_seed(m)) return "0";
    const auto &src=op.ops[1];
    const bool narrow=op.ops[0].reg.value!=dst;
    if (narrow && m==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
        return integer(static_cast<std::uint32_t>(src.imm.value.u));
    // Preserve the original load width and the order of extensions.
    // LEA and MOVZX already have an explicit unsigned result.
    auto expr=move_input(image,ip,op,true,infer);
    if (narrow && !expr.empty() && m!=ZYDIS_MNEMONIC_LEA && m!=ZYDIS_MNEMONIC_MOVZX)
        expr="u32("+expr+")";
    return expr;
}

// A scheduled alternative may invert the test or move the taken arm
// before the fall-through. Verify both physical entries before turning
// the two assignments into lazy operands of a single conditional.
std::optional<BodyRow> assignment_choice(const Image &image,const FunctionCode &code,
        FunctionBody &body,std::size_t pos,std::size_t size,unsigned &used) {
    using Kind=BodyRowKind;
    if (size-pos<5) return {};
    const auto at=[&](unsigned n) -> const BodyRow & {
        return body.compact_at(body.compact_rows.empty() ? pos+n : body.compact_rows[pos+n]);
    };
    const auto &head=at(0);
    const bool taken=head.region==RegionForm::Taken;
    if ((!taken && head.region!=RegionForm::If) || !head.op || head.has_action() || head.compact_exit() ||
        head.op->inline_guard || head.op->loop_latch || !head.op->destination || !head.op->direct ||
        head.op->destination->incoming!=head.op->branch_edges() || head.op->destination->non_branch_entry)
        return {};
    // Each arm is one assignment, or a pair of updates proved to be
    // a single register expression by half_update.
    const auto extra=[&](unsigned n) -> const BodyRow * {
        return half_candidate(at(n)) && at(n+1).kind!=Kind::Text ? &at(n+1) : nullptr;
    };
    const auto *left_tail=extra(1);
    const auto mid=left_tail ? 3u : 2u;
    if (size-pos<mid+3) return {};
    const auto *right_tail=extra(mid+1);
    used=mid+3+unsigned(right_tail!=nullptr);
    if (size-pos<used) return {};
    const auto &left=at(1),&pivot=at(mid),&right=at(mid+1),&close=at(used-1);
    if (pivot.kind!=Kind::Text || pivot.text!="} else {" || close.kind!=Kind::Text || close.text!="}" ||
        pivot.indented!=head.indented || close.indented!=head.indented) return {};
    const auto arm=[&](const BodyRow &r) {
        return (r.kind==Kind::Statement || r.kind==Kind::Copy || r.kind==Kind::Update) &&
               r.op && r.region==RegionForm::None && !r.compact_label && !r.compact_exit() &&
               r.indented==head.indented+1 && r.compact_count==1 &&
               r.op->ins.operand_count_visible>=2 && !(r.op->ins.attributes&special_prefix);
    };
    if (!arm(left) || !arm(right)) return {};
    const auto far=code.ops.find((taken ? left : right).rva),near=code.ops.find((taken ? right : left).rva);
    if (far==code.ops.end() || far==code.ops.begin() || far->first!=*head.op->direct ||
        near==code.ops.end() || near==code.ops.begin() || near->second.incoming ||
        &std::prev(near)->second!=head.op || std::prev(near)->first+head.op->ins.length!=near->first)
        return {};
    const auto before=std::prev(far);
    if (before->first+before->second.ins.length==far->first && !terminal(before->second)) return {};

    const auto &a=*left.op,&b=*right.op;
    const auto &x=a.ops[0],&y=b.ops[0];
    if (x.type!=y.type) return {};
    const bool saved=head.saved_input || left.saved_input || right.saved_input ||
                     (left_tail && left_tail->saved_input) || (right_tail && right_tail->saved_input);
    if (x.size!=y.size) {
        if (x.type!=ZYDIS_OPERAND_TYPE_REGISTER || left_tail || right_tail) return {};
        auto text=register_choice(image,code,head,left,right,taken,nullptr);
        if (text.empty()) return {};
        return BodyRow{.rva=head.rva,.kind=Kind::Text,.saved_input=saved,
                       .indented=head.indented,.op=nullptr,.text=std::move(text)};
    }
    if ((left_tail || right_tail) && (x.type!=ZYDIS_OPERAND_TYPE_REGISTER || xmm_operand(x))) return {};
    std::string dst,yes,no,end=")";
    if (x.type==ZYDIS_OPERAND_TYPE_MEMORY) {
        // A Copy row has already proved its intermediate dead. Its final
        // store still needs exactly the same address in both arms.
        if (a.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || b.ins.mnemonic!=ZYDIS_MNEMONIC_MOV ||
            a.ins.address_width!=b.ins.address_width || x.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
            y.mem.type!=x.mem.type || x.mem.segment!=y.mem.segment || x.mem.base!=y.mem.base ||
            x.mem.index!=y.mem.index || x.mem.scale!=y.mem.scale) return {};
        const auto store_ip=[&](const BodyRow &r) {
            return r.kind==Kind::Copy ? r.rva+code.ops.find(r.rva)->second.ins.length : r.rva;
        };
        const auto ip=store_ip(left),other=store_ip(right);
        if (x.mem.base==ZYDIS_REGISTER_RIP || x.mem.base==ZYDIS_REGISTER_EIP) {
            const auto target=xref::static_address(image,ip,a.ins,x);
            if (!target || target!=xref::static_address(image,other,b.ins,y)) return {};
        } else if (x.mem.disp.value!=y.mem.disp.value) return {};
        // Keep an update in the predicate separate from a possibly
        // aliased store. No comparison in a folded chain may write memory.
        for (auto it=code.ops.find(head.rva);it!=near;++it) {
            if (it==code.ops.end() || it->first>near->first) return {};
            const auto &op=it->second;
            if (op.ins.operand_count_visible && op.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                (op.ops[0].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) return {};
        }
        dst=value(image,ip,a,x);
        if (dst.empty() || dst!=value(image,other,b,y)) return {};
    } else if (x.type==ZYDIS_OPERAND_TYPE_REGISTER && x.reg.value==y.reg.value) {
        if (xmm_operand(x)) {
            const auto m=a.ins.mnemonic;
            if (left.kind!=Kind::Statement || right.kind!=Kind::Statement || b.ins.mnemonic!=m ||
                (m!=ZYDIS_MNEMONIC_MOVSS && m!=ZYDIS_MNEMONIC_MOVSD) ||
                !scalar_transfer(a) || !scalar_transfer(b) || a.ops[1].type!=b.ops[1].type) return {};
            // Legacy memory loads clear the high lanes. Register moves
            // preserve them, so the two forms cannot share a destination.
            const unsigned bits=m==ZYDIS_MNEMONIC_MOVSS ? 32 : 64;
            if (a.ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY) {
                dst=reg(x.reg.value)+"={";
                end+=(!a.names && !b.names) ? "}" : bits==32 ? ",0,0,0}" : ",0}";
            } else dst=reg(x.reg.value)+".f"+std::to_string(bits)+"=";
            yes=scalar_value(image,left.rva,a,a.ops[1],bits);
            no=scalar_value(image,right.rva,b,b.ops[1],bits);
        } else {
            if (x.size<32 || full_register(x.reg.value)==ZYDIS_REGISTER_RSP) return {};
            dst=reg(x.reg.value);
        }
    } else return {};
    if (!xmm_operand(x)) {
        const auto input=[&](const BodyRow &r,const BodyRow *tail)->std::string {
            if (tail) return half_update(image,code,r,*tail);
            const auto &op=*r.op;
            if (op.ins.cpu_flags && (op.live_flags_after&written_flags(*op.ins.cpu_flags))) return {};
            if (r.kind==Kind::Update) return update_expression(image,code,r,true);
            const auto m=op.ins.mnemonic;
            if (r.kind==Kind::Statement && x.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                (compound_operator(m) || integer_shift(m))) {
                if (choice_zero(op)) return "0";
                return update_value(image,r.rva,op,true);
            }
            const auto &source=r.kind==Kind::Copy ? code.ops.find(r.rva)->second : op;
            if (update_seed(source.ins.mnemonic))
                return move_input(image,r.rva,source,true,!op.names || op.names->field.empty());
            return {};
        };
        yes=input(left,left_tail);
        no=input(right,right_tail);
        dst+="=";
    }
    if (yes.empty() || no.empty()) return {};
    auto condition=branch_expression(image,code,head,taken,nullptr);
    if (condition.empty()) return {};
    auto text=dst+"("+condition+" ? "+yes+" : "+no+end;
    if (text.size()>128) return {};
    return BodyRow{.rva=head.rva,.kind=Kind::Text,.saved_input=saved,
                   .indented=head.indented,.op=nullptr,.text=std::move(text)};
}

// Compact assignments to the same physical register. An if/else has
// two lazy inputs. A default before an inline guard must be a pure copy,
// and neither the comparison nor the selected input may observe it.
std::optional<BodyRow> branch_select(const Image &image,const FunctionCode &code,FunctionBody &body,
                                     std::size_t pos,std::size_t size,unsigned &consumed) {
    using Kind=BodyRowKind;
    const auto at=[&](std::size_t n)->const BodyRow& {
        const auto i=pos+n;
        return body.compact_at(body.compact_rows.empty() ? i : body.compact_rows[i]);
    };
    const auto &first=at(0);
    const bool seed=first.kind==Kind::Statement;
    if (seed && (first.compact_count!=1 || first.compact_exit() || first.op->incoming ||
                 first.op->loop_head || first.op->ins.operand_count_visible!=2)) return {};
    const auto &head=at(seed);
    if (head.kind!=Kind::Condition || head.has_action() || head.compact_exit() || head.compact_label ||
        head.indented!=first.indented || head.op->comparisons!=1 || head.op->pair!=FunctionOp::Single ||
        head.op->inline_guard!=seed || head.op->loop_latch || !head.op->destination ||
        !head.op->direct || head.op->destination->incoming!=1) return {};
    if (seed ? (!head.op->guard || head.region!=RegionForm::None) :
               (head.region!=RegionForm::If || size-pos<5)) return {};
    const auto cmp=code.ops.find(head.rva);
    if (cmp==code.ops.end() || cmp->second.incoming ||
        (cmp->second.ins.mnemonic!=ZYDIS_MNEMONIC_CMP && cmp->second.ins.mnemonic!=ZYDIS_MNEMONIC_TEST)) return {};
    const auto branch=std::next(cmp);
    if (branch==code.ops.end() || &branch->second!=head.op || branch->second.incoming) return {};
    const auto action=std::next(branch);
    if (action==code.ops.end() || action->first!=branch->first+head.op->ins.length || action->second.incoming) return {};
    const auto &yes=action->second;
    const auto &other=seed ? first : at(3);
    if (other.kind!=Kind::Statement || other.compact_count!=1 || other.compact_exit() || other.compact_label) return {};
    const auto &no=*other.op;
    if (seed) {
        if (first.rva+no.ins.length!=head.rva || *head.op->direct!=action->first+yes.ins.length ||
            no.ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY) return {};
    } else {
        const auto &arm=at(1),&bridge=at(2),&close=at(4);
        if (arm.kind!=Kind::Statement || arm.op!=&yes || arm.compact_count!=1 || arm.compact_exit() ||
            arm.compact_label || arm.indented!=head.indented+1 || other.indented!=arm.indented ||
            bridge.kind!=Kind::Text || bridge.text!="} else {" || close.kind!=Kind::Text ||
            close.text!="}" || close.indented!=head.indented || other.rva!=*head.op->direct) return {};
    }
    const auto dst=choice_register(yes,no);
    if (dst==ZYDIS_REGISTER_NONE) return {};
    const auto full=full_register(dst);
    if (seed) {
        const auto reads=[&](const ZydisDecodedOperand &v) {
            return uses_address(v,full) || (v.type==ZYDIS_OPERAND_TYPE_REGISTER && full_register(v.reg.value)==full);
        };
        if (reads(yes.ops[1]) || reads(cmp->second.ops[0]) || reads(cmp->second.ops[1])) return {};
    }
    consumed=seed ? 2u : 5u;
    bool returns=false;
    const bool mixed=yes.ops[0].size!=no.ops[0].size;
    if (!mixed && size-pos>consumed && full==ZYDIS_REGISTER_RAX) {
        const auto &ret=at(consumed);
        const auto join=seed ? *head.op->direct : at(4).rva;
        returns=ret.rva==join && ret.indented==head.indented && ret.kind==Kind::ReturnValue &&
                ret.op->ins.mnemonic==ZYDIS_MNEMONIC_RET && ret.result_bits==yes.ops[0].size &&
                ret.op->incoming==1 && !ret.compact_label;
        if (returns) ++consumed;
    }
    const auto left=choice_input(image,action->first,yes,dst,!returns);
    const auto right=choice_input(image,other.rva,no,dst,!returns);
    if (left.empty() || right.empty()) return {};
    auto condition=predicate(image,cmp,opposite(head.op->ins.mnemonic),true,mixed ? 64 : yes.ops[0].size);
    auto text=(returns ? "return (" : reg(dst)+"=(")+condition+" ? "+left+" : "+right+")";
    if (text.size()>128) return {};
    return BodyRow{.rva=first.rva,.kind=Kind::Text,
                   .saved_input=bool(head.saved_input || other.saved_input || (!seed && at(1).saved_input)),
                   .indented=first.indented,.op=nullptr,.text=std::move(text)};
}

// CMP may observe the old destination before a MOV supplies CMOV's
// default. The gap has a single entry, and only a pure register or
// immediate write may be omitted when the condition holds.
std::string choice_default(const Image &image,const BodyRow &row,const FunctionOp &select) {
    if (row.kind!=BodyRowKind::Statement || row.op->ins.mnemonic!=ZYDIS_MNEMONIC_MOV ||
        row.op->names || row.op->object_inputs[1]) return {};
    const auto &dst=row.op->ops[0],&src=row.op->ops[1];
    const auto &out=select.ops[0];
    if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || dst.size<32 || dst.size>out.size ||
        full_register(dst.reg.value)!=full_register(out.reg.value) || full_register(dst.reg.value)==ZYDIS_REGISTER_RSP ||
        out.reg.value==select.ops[1].reg.value ||
        (src.type!=ZYDIS_OPERAND_TYPE_REGISTER && src.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE)) return {};
    auto term=move_input(image,row.rva,*row.op,true);
    if (dst.size<out.size && (src.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || src.imm.value.u>0x7fffffffu))
        term="u32("+term+")";
    return term;
}

} // namespace

// An untargeted run of NOPs before an aligned join is not a loop
// statement. Check the physical bytes represented by the row, even after
// a cold arm moved. Keep entry padding, landing sites and partial views.
bool alignment_before_join(const FunctionCode &code,const BodyRow &row,const BodyRow &next) {
    if (next.kind!=BodyRowKind::Text || (next.text!="do {" && !next.text.starts_with('L')) ||
        next.indented!=row.indented || next.rva<=row.rva || next.rva-row.rva>=32 || (next.rva&7) ||
        row.rva==code.ops.begin()->first) return false;
    auto it=code.ops.find(row.rva);
    for (auto ip=row.rva;ip<next.rva;++it) {
        if (it==code.ops.end() || it->first!=ip) return false;
        const auto &op=it->second;
        if (op.ins.mnemonic!=ZYDIS_MNEMONIC_NOP || op.incoming || op.loop_head || op.guard_end ||
            (op.ins.attributes&special_prefix) || op.ins.length>next.rva-ip) return false;
        ip+=op.ins.length;
    }
    return it!=code.ops.end() && it->first==next.rva && it->second.incoming;
}

namespace {
// An untyped terminal arm may be a write and a near RET. Only a
// complete arm with no intervening entry can move into its guard.
std::string guard_status(const BodyRow &write,const BodyRow &ret) {
    if (write.kind!=BodyRowKind::Statement || write.compact_exit() || write.count!=1 ||
        write.compact_count!=1 || ret.kind!=BodyRowKind::Statement || ret.compact_exit() ||
        ret.indented!=write.indented || ret.compact_label || ret.saved_input || ret.count!=1 ||
        ret.compact_count!=1 || !ret.op || ret.op->non_branch_entry || ret.op->names) return {};
    const auto &ins=ret.op->ins;
    if (ins.mnemonic!=ZYDIS_MNEMONIC_RET || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
        ins.operand_count_visible || ins.raw.prefix_count || ins.operand_width!=64) return {};
    return status_return(write);
}

// Two arms can start with the same register load and differ by only one
// more operation. Preserve the comparison before the load if it reads
// memory or depends on the overwritten register. Never move a read from
// one arm to a path on which it was not executed.
struct SharedPrefix {
    BodyRow common,guard;
    std::string capture;
};
std::optional<SharedPrefix> shared_prefix(const Image &image,const FunctionCode &code,
                                        FunctionBody &body,std::size_t pos) {
    using Kind=BodyRowKind;
    const auto at=[&](unsigned n) -> const BodyRow & {
        return body.compact_at(body.compact_rows.empty() ? pos+n : body.compact_rows[pos+n]);
    };
    const auto &head=at(0),&end=at(5);
    const bool taken=head.region==RegionForm::Taken;
    if ((!taken && head.region!=RegionForm::If) || head.compact_label || head.compact_exit() ||
        head.has_action() || end.kind!=Kind::Text || end.text!="}" || end.indented!=head.indented ||
        head.op->comparisons!=1 || head.op->compare_back || head.op->pair!=FunctionOp::Single ||
        head.op->inline_guard || head.op->loop_latch || !head.op->destination ||
        head.op->destination->incoming!=1 || head.op->destination->non_branch_entry) return {};
    const bool longer=at(2).kind!=Kind::Text;
    const auto &pivot=at(longer ? 3 : 2),&a=at(1),&b=at(longer ? 4 : 3),&last=at(longer ? 2 : 4);
    if (pivot.kind!=Kind::Text || pivot.text!="} else {" || pivot.indented!=head.indented) return {};
    const auto simple=[&](const BodyRow &r) {
        if (r.kind!=Kind::Statement || r.region!=RegionForm::None || r.compact_label || r.compact_exit() ||
            r.indented!=head.indented+1 || r.compact_count!=1 || r.count!=1 || !r.op ||
            r.op->non_branch_entry || r.op->ins.operand_count_visible!=2 ||
            (r.op->ins.attributes&special_prefix)) return false;
        const auto m=r.op->ins.mnemonic;
        const auto &dst=r.op->ops[0];
        return (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_LEA || extending_move(m)) &&
               dst.type==ZYDIS_OPERAND_TYPE_REGISTER && dst.size>=32 && integer_operand(dst) &&
               full_register(dst.reg.value)!=ZYDIS_REGISTER_RSP;
    };
    if (!simple(a) || !simple(b) || !simple(last) || a.saved_input!=b.saved_input ||
        a.op->names || b.op->names || a.op->object_inputs!=b.op->object_inputs ||
        a.op->ins.length!=b.op->ins.length || (a.op->ins.attributes&ZYDIS_ATTRIB_IS_RELATIVE)) return {};
    const auto &near=taken ? b : a,&far=taken ? a : b,&first=longer ? a : b;
    const auto cmp=code.ops.find(head.rva);
    if (cmp==code.ops.end() || (cmp->second.ins.mnemonic!=ZYDIS_MNEMONIC_CMP &&
        cmp->second.ins.mnemonic!=ZYDIS_MNEMONIC_TEST) || std::next(cmp)==code.ops.end() ||
        &std::next(cmp)->second!=head.op || head.op->incoming || head.op->non_branch_entry ||
        cmp->second.incoming || cmp->second.non_branch_entry || near.op->incoming || last.op->incoming ||
        std::uint64_t(head.rva)+cmp->second.ins.length+head.op->ins.length!=near.rva ||
        head.op->destination!=far.op || head.op->direct!=far.rva ||
        std::uint64_t(first.rva)+first.op->ins.length!=last.rva) return {};
    const auto x=image.at(a.rva,true),y=image.at(b.rva,true);
    const auto length=a.op->ins.length;
    if (x.size()<length || y.size()<length || !std::equal(x.begin(),x.begin()+length,y.begin())) return {};
    auto test=branch_expression(image,code,head,taken==longer,nullptr);
    if (test.empty()) return {};
    bool capture=false;
    for (unsigned i=0;i<2;++i) {
        const auto &src=cmp->second.ops[i];
        capture|=src.type==ZYDIS_OPERAND_TYPE_MEMORY || (src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                 full_register(src.reg.value)==full_register(a.op->ops[0].reg.value));
    }
    if (capture && !condition_name_available(code)) return {};
    auto action=compact_operation(image,code,body,last);
    if (action.empty()) return {};
    auto common=near;
    common.indented=head.indented;
    BodyRow guard{.rva=capture ? last.rva : head.rva,.kind=Kind::Text,
        .saved_input=bool(head.saved_input || last.saved_input),.indented=head.indented,
        .op=nullptr,.text="if ("+(capture ? "cond" : test)+") "+action};
    if (body.track_sources) {
        const auto id=[&](unsigned n) {return body.compact_rows.empty() ? pos+n : body.compact_rows[pos+n];};
        body.include_source(common,id(longer ? 4 : 3));
        body.include_source(common,id(1));
        body.include_source(guard,id(0));
        body.include_source(guard,id(longer ? 2 : 4));
    }
    return SharedPrefix{std::move(common),std::move(guard),capture ? std::move(test) : std::string{}};
}

void compact_labels(const Image &image,const FunctionCode &code,FunctionBody &body,CallFlags &proof) {
    if (image.legacy_text && image.project && image.project->has_comments()) return;
    if (!code.has_targets && !body.inline_assembly &&
        (body.rows.size()<2 || std::none_of(body.rows.begin(),body.rows.end(),half_candidate))) return;
    CompactRows rows{body};
    const auto size=rows.size;
    std::optional<bool> condition_name;
    const bool window_transfers=code.windowed &&
        (!code.jumps.empty() || !code.switches.empty() || !code.transfers.empty());
    const bool choices=!image.project && !code.overlap && !code.fragment && code.partial.empty() && !window_transfers;
    const bool trim_padding=(!image.project || !image.legacy_text) && !code.overlap && !code.fragment && code.partial.empty();
    auto save_condition=[&](std::size_t id,std::string expr) {
        const auto &label=body.compact_at(id);
        const auto prefix=label.compact_label ? "L"+hex_rva(label.rva)+": " : std::string{};
        BodyRow row{.rva=label.rva,.kind=BodyRowKind::Text,.saved_input=label.saved_input,
                    .indented=label.indented,.op=nullptr,.text=prefix+"cond="+expr};
        body.include_source(row,id);
        rows.emit(std::move(row));
    };
    rows.run([&](std::size_t i,std::size_t id,BodyRow &label)->std::size_t {
        if (trim_padding && label.kind==BodyRowKind::Text && i+1<size &&
            (label.text=="nop" || label.text.starts_with("/* ")) &&
            alignment_before_join(code,label,body.compact_at(rows.id_at(i+1)))) {
            return 1;
        }
        if (half_candidate(label) && i+1<size && trim_padding && !code.windowed &&
            !code.transfers.contains(label.rva) && !code.transfers.contains(body.compact_at(rows.id_at(i+1)).rva)) {
            const auto &next=body.compact_at(rows.id_at(i+1));
            auto rhs=half_update(image,code,label,next);
            if (!rhs.empty()) {
                BodyRow row{.rva=label.rva,.kind=BodyRowKind::Text,
                    .saved_input=bool(label.saved_input || next.saved_input),.indented=label.indented,
                    .op=nullptr,.text=reg(label.op->ops[0].reg.value)+"="+rhs};
                rows.sources(row,i,2);
                rows.emit(std::move(row));
                return 2;
            }
        }
        if (choices && i+1<size && (!label.compact_label || (label.conditional() && !code.windowed)) &&
            (label.kind==BodyRowKind::Condition || label.kind==BodyRowKind::LoadedCondition ||
             label.kind==BodyRowKind::FlagCondition ||
             (label.kind==BodyRowKind::Statement && body.compact_at(rows.id_at(i+1)).kind==BodyRowKind::Condition))) {
            if (label.kind==BodyRowKind::Condition && size-i>=6 && !code.windowed) {
                if (auto shared=shared_prefix(image,code,body,i)) {
                    if (!shared->capture.empty()) save_condition(id,std::move(shared->capture));
                    rows.emit(std::move(shared->common));
                    rows.emit(std::move(shared->guard));
                    return 6;
                }
            }
            unsigned used=0;
            auto choice=branch_select(image,code,body,i,size,used);
            if (!choice && label.conditional())
                choice=assignment_choice(image,code,body,i,size,used);
            if (choice) {
                // A jump to the test still enters at the same operation.
                // Keep the label on the expression, never inside an arm.
                if (label.compact_label) choice->text.insert(0,"L"+hex_rva(label.rva)+": ");
                rows.sources(*choice,i,used);
                rows.emit(std::move(*choice));
                return used;
            }
        }
        if ((label.kind==BodyRowKind::Assembly || label.kind==BodyRowKind::ShortAssembly) && i+1<size) {
            const auto [distance,capture,select]=flag_span(image,code,body,i,size,proof);
            if (capture && !condition_name) condition_name=condition_name_available(code);
            if (select!=ZYDIS_MNEMONIC_INVALID && (!capture || *condition_name)) {
                auto row=body.compact_at(rows.id_at(i+distance));
                const auto &op=*row.op;
                const bool set=op.ins.meta.category==ZYDIS_CATEGORY_SETCC;
                const auto dst=value(image,row.rva,op,op.ops[0]);
                // SETcc writes exactly zero or one. TEST's nonzero mask
                // alone is enough for a condition, but not for that byte.
                auto test=set && !capture ? memory_order_test(image,label.rva,*label.op,select) : std::string{};
                const bool typed=!test.empty();
                if (!typed) test=predicate(image,code.ops.find(label.rva),select,!set,op.ops[0].size);
                auto other=!set && distance==2 ? choice_default(image,body.compact_at(rows.id_at(i+1)),op) : std::string{};
                const bool seeded=!other.empty();
                if (seeded) {
                    row.rva=label.rva;
                    row.saved_input|=label.saved_input || body.compact_at(rows.id_at(i+1)).saved_input;
                } else if (capture) {
                    save_condition(id,std::move(test));
                    test="cond";
                } else {
                    row.saved_input|=label.saved_input;
                    if (distance==1) row.rva=label.rva;
                }
                body.include_source(row,id);
                if (seeded) body.include_source(row,rows.id_at(i+1));
                body.include_source(row,rows.id_at(i+distance));
                row.kind=BodyRowKind::Text;
                row.op=nullptr;
                row.text=set ? dst+"="+(capture || typed ? test : "("+test+")") :
                    dst+"=("+test+" ? "+reg(op.ops[1].reg.value)+" : "+(seeded ? other : dst)+")";
                rows.replace(i+distance,std::move(row));
                rows.assembly_changed=true;
                return seeded ? 2 : 1;
            }
            if (distance && (!capture || *condition_name) &&
                compact_flag_test(image,code,label,body.compact_at(rows.id_at(i+distance)),
                    distance==1 && i+2<size ? &body.compact_at(rows.id_at(i+2)) : nullptr,proof,distance!=1,capture)) {
                auto row=body.compact_at(rows.id_at(i+distance));
                row.kind=BodyRowKind::FlagCondition;
                row.count=static_cast<std::uint8_t>(distance+1);
                row.text.clear();
                if (distance==1) {
                    row.rva=label.rva;
                    row.compact_label=label.compact_label;
                }
                if (capture) {
                    save_condition(id,predicate(image,code.ops.find(label.rva),captured_test(row.op->ins.mnemonic),true));
                    row.count=1;
                } else if (result_sets_zero_sign(label.op->ins,label.op->ops)) {
                    auto update=label;
                    update.kind=BodyRowKind::Statement;
                    update.text.clear();
                    rows.emit(std::move(update));
                } else row.saved_input|=label.saved_input;
                // Revisit the combined row so it can keep a single inline action.
                rows.replace(i+distance,std::move(row));
                rows.assembly_changed=true;
                return 1;
            }
        }
        if (i+1<size && label.kind==BodyRowKind::Text && label.text.starts_with('L')) {
            auto &next=body.compact_at(rows.id_at(i+1));
            if (next.rva==label.rva && next.indented==label.indented && !next.result_bits &&
                next.kind!=BodyRowKind::Text && next.kind!=BodyRowKind::SwitchPage &&
                next.kind!=BodyRowKind::ReturnValue && next.kind!=BodyRowKind::FloatReturn) {
                next.compact_label=true;
                return 1;
            }
        }
        // A compact guard may contain one action or a proven write/RET
        // pair. Keep the guard RVA and the original decompile rows.
        const bool compound=label.kind==BodyRowKind::Text && label.region==RegionForm::If &&
                            label.text.ends_with(") {");
        const bool gate=(label.kind==BodyRowKind::Condition || label.kind==BodyRowKind::LoadedCondition ||
                         label.kind==BodyRowKind::FlagCondition) &&
                        (label.region==RegionForm::If || label.region==RegionForm::Taken ||
                         (label.region==RegionForm::None && label.op->guard && !label.op->inline_guard));
        if (i+2<size && !label.has_action() && (compound || gate)) {
            const auto action=rows.id_at(i+1);
            const auto &mid=body.compact_at(action),&end=body.compact_at(rows.id_at(i+2));
            auto closes=[&](const BodyRow &r) {
                return r.kind==BodyRowKind::Text && r.text=="}" && r.indented==label.indented;
            };
            if (mid.indented==label.indented+1 && mid.kind!=BodyRowKind::Text && mid.kind!=BodyRowKind::SwitchPage &&
                !mid.conditional() && mid.region==RegionForm::None && !mid.compact_label) {
                if (!compound && closes(end) && !ordered_call_setup(mid) && (!image.project ||
                    (image.project->label(mid.rva).empty() && image.project->label(end.rva).empty()))) {
                    // The full view still needs the original guard and its action as distinct rows.
                    auto row=label;
                    row.inline_action=static_cast<std::uint32_t>(action+1);
                    row.text.clear();
                    rows.emit(std::move(row));
                    return 3;
                } else if (choices && code.bound && !code.inferred && !code.windowed && !label.compact_exit() &&
                           mid.op && !mid.op->non_branch_entry && !code.transfers.contains(mid.rva)) {
                    std::string text;
                    const bool single=closes(end);
                    if (!single && i+3<size && closes(body.compact_at(rows.id_at(i+3)))) text=guard_status(mid,end);
                    else if (compound && single && (mid.kind==BodyRowKind::Statement ||
                             mid.kind==BodyRowKind::ReturnValue || mid.kind==BodyRowKind::Select ||
                             mid.kind==BodyRowKind::Vector || mid.kind==BodyRowKind::Update)) {
                        text=compact_operation(image,code,body,mid);
                        if (text.size()+label.text.size()>140) text.clear();
                    }
                    if (!text.empty()) {
                        if (compound) {
                            auto row=label;
                            row.region=RegionForm::None;
                            row.saved_input|=mid.saved_input;
                            row.text.pop_back(); // opening brace
                            row.text+=text;
                            body.include_source(row,action);
                            if (!single) body.include_source(row,rows.id_at(i+2));
                            // This action has already been rendered into
                            // the compound guard. Keep its own machine PC
                            // separate from any calls tested by the guard.
                            if (single && mid.kind==BodyRowKind::Statement &&
                                mid.op->ins.mnemonic==ZYDIS_MNEMONIC_CALL)
                                body.project_call(row,mid.rva);
                            rows.emit(std::move(row));
                        } else {
                            auto row=label;
                            BodyRow inline_row{.rva=mid.rva,.kind=BodyRowKind::Text,
                                .saved_input=mid.saved_input,.op=nullptr,.text=std::move(text)};
                            body.include_source(inline_row,action);
                            if (!single) body.include_source(inline_row,rows.id_at(i+2));
                            row.inline_action=static_cast<std::uint32_t>(rows.add(std::move(inline_row))+1);
                            row.text.clear();
                            rows.emit(std::move(row));
                        }
                        return single ? 3 : 4;
                    }
                }
            }
        }
        return 0;
    });
}

bool consumes_comparison(const Image &image,const FunctionCode &code,const FunctionOp &cmp,
                         OpIterator use,std::optional<CallFlags> &proof) {
    const auto &select=use->second;
    if (cmp.ins.mnemonic!=ZYDIS_MNEMONIC_CMP && cmp.ins.mnemonic!=ZYDIS_MNEMONIC_TEST) return false;
    if (select.incoming || select.non_branch_entry || select.folded ||
        (select.ins.attributes & special_prefix) || !cmp.ins.cpu_flags) return false;
    // A CMOV with a memory source performs its load on either outcome. A
    // register-only choice or SETcc can express the original effects exactly.
    const auto category=select.ins.meta.category;
    if (category!=ZYDIS_CATEGORY_SETCC && (category!=ZYDIS_CATEGORY_CMOV ||
        select.ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER)) return false;
    if (!comparison_supported(cmp,branch_for_select(select.ins.mnemonic))) return false;
    const auto bits=written_flags(*cmp.ins.cpu_flags);
    if (!(select.live_flags_after&bits)) return true;
    if (image.is_macho() || image.legacy_text || image.project || code.windowed || code.fragment || code.overlap ||
        !code.local_branches_known() || code.cfg_eh || code.transfers.contains(use->first) ||
        select.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
    if (!proof) proof.emplace(image);
    return flags_unused_after(code,use,bits,*proof);
}

// The default value often sits immediately before CMOV. Fold only
// register/immediate seeds, with exactly the same width. If the seed
// precedes the comparison, that comparison must not observe the write.
bool select_default(const Image &image,const BodyRow &prior,const FunctionOp &select,
                    std::uint32_t ip,const FunctionOp *cmp) {
    if (select.ins.meta.category!=ZYDIS_CATEGORY_CMOV || prior.kind!=BodyRowKind::Statement ||
        prior.op->ins.mnemonic!=ZYDIS_MNEMONIC_MOV || prior.op->incoming || prior.op->loop_head ||
        prior.rva+prior.op->ins.length!=ip) return false;
    const auto &dst=prior.op->ops[0],&src=prior.op->ops[1];
    if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || dst.size<32 || dst.reg.value!=select.ops[0].reg.value ||
        select.ops[1].reg.value==dst.reg.value ||
        (src.type!=ZYDIS_OPERAND_TYPE_REGISTER && src.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE)) return false;
    if (cmp) {
        if (cmp->incoming || cmp->loop_head) return false;
        for (unsigned i=0;i<2;++i) {
            const auto &v=cmp->ops[i];
            if (v.type==ZYDIS_OPERAND_TYPE_MEMORY || (v.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                full_register(v.reg.value)==full_register(dst.reg.value))) return false;
        }
    }
    if (!image.project) return true;
    auto marked=[&](std::uint32_t at) {
        return !image.project->comment(at).empty() || !image.project->label(at).empty();
    };
    return !marked(prior.rva) && !marked(ip) && (!cmp || !marked(ip+cmp->ins.length));
}

unsigned anchor_cost(std::uint32_t ip) {
    // Another compact JSON record contributes its delimiters, RVA and text
    // keys. Decimal RVA digits occupy groups of up to three.
    return 7+(ip>=1000)+(ip>=1000000)+(ip>=1000000000);
}

// The first comparison in a short-circuit chain always runs. Its temporary
// can be replaced by a single load or LEA only if every continuation
// loses that value before reading it. Keep the original instruction PC.
// Select the physical input of CMP/TEST/BT. A low slice of an extension
// is the original memory value only at the source width. Reject other
// slices, especially AH, and never drop a second use of the destination.
ZydisRegister compared_input(const FunctionOp &load,const FunctionOp &test) {
    const auto reg=load.ops[0].reg.value;
    auto used=ZYDIS_REGISTER_NONE;
    for (unsigned i=0;i<2;++i) {
        const auto &v=test.ops[i];
        if (v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) continue;
        if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER) return ZYDIS_REGISTER_NONE;
        if (full_register(v.reg.value)!=full_register(reg)) continue;
        if (used!=ZYDIS_REGISTER_NONE && (test.ins.mnemonic!=ZYDIS_MNEMONIC_TEST || used!=v.reg.value))
            return ZYDIS_REGISTER_NONE;
        used=v.reg.value;
        if (used!=reg && (!extending_move(load.ins.mnemonic) || v.size!=load.ops[1].size ||
            (used>=ZYDIS_REGISTER_AH && used<=ZYDIS_REGISTER_BH))) return ZYDIS_REGISTER_NONE;
    }
    return used;
}

// One indirection in the comparison, distinct from the data register
// case. Keep both memory reads in order and the original width of each.
bool compared_pointer(const FunctionOp &load,const FunctionOp &test) {
    if (load.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || load.ops[0].size!=64 ||
        test.ins.address_width!=64 || test.ins.mnemonic==ZYDIS_MNEMONIC_BT || test.names ||
        (test.ins.attributes&special_prefix)) return false;
    const auto reg=load.ops[0].reg.value;
    const unsigned index=test.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY ? 0u : 1u;
    const auto &mem=test.ops[index],&other=test.ops[1-index];
    return mem.type==ZYDIS_OPERAND_TYPE_MEMORY && mem.mem.type==ZYDIS_MEMOP_TYPE_MEM &&
           mem.mem.base==reg && full_register(mem.mem.index)!=reg &&
           (other.type==ZYDIS_OPERAND_TYPE_IMMEDIATE ||
            (other.type==ZYDIS_OPERAND_TYPE_REGISTER && full_register(other.reg.value)!=reg));
}

// Fold the pointer preceding an extension under the same restrictions
// as an ordinary double load. The second write must kill the base.
bool predicate_base(const BodyRow &base,const BodyRow &last) {
    if (base.kind!=BodyRowKind::Statement || last.kind!=BodyRowKind::Statement ||
        base.indented!=last.indented || base.rva+base.op->ins.length!=last.rva) return false;
    const auto &first=*base.op,&read=*last.op;
    if (read.incoming || read.names || !extending_move(read.ins.mnemonic) ||
        first.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || first.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        first.ops[0].size!=64 || first.ops[1].type!=ZYDIS_OPERAND_TYPE_MEMORY ||
        read.ops[0].size<32 || read.ins.address_width!=64) return false;
    const auto base_reg=first.ops[0].reg.value;
    return full_register(read.ops[0].reg.value)==base_reg &&
           read.ops[1].mem.base==base_reg && full_register(read.ops[1].mem.index)!=base_reg;
}

bool loaded_condition(const Image &image,const FunctionCode &code,const BodyRow &previous,
                      OpIterator cmp,unsigned &budget) {
    const bool nested=previous.kind==BodyRowKind::PointerLoad;
    if (!budget || (previous.kind!=BodyRowKind::Statement && !nested) || cmp->second.incoming ||
        cmp==code.ops.begin() || (nested && image.project)) return false;
    const auto last=std::prev(cmp);
    if (&last->second!=previous.op || last->first+last->second.ins.length!=cmp->first) return false;
    const auto &load=*previous.op;
    const auto m=load.ins.mnemonic;
    const bool address=m==ZYDIS_MNEMONIC_LEA;
    if ((!address && m!=ZYDIS_MNEMONIC_MOV && !extending_move(m)) ||
        load.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || (address && load.ops[0].size<32) ||
        load.ops[1].type!=ZYDIS_OPERAND_TYPE_MEMORY || (load.ins.attributes&special_prefix) ||
        (address ? load.ins.address_width!=64 : load.ops[1].mem.type!=ZYDIS_MEMOP_TYPE_MEM)) return false;
    const auto &test=cmp->second;
    const auto reg=load.ops[0].reg.value;
    if ((test.ins.mnemonic!=ZYDIS_MNEMONIC_TEST && test.ins.mnemonic!=ZYDIS_MNEMONIC_CMP &&
         test.ins.mnemonic!=ZYDIS_MNEMONIC_BT) || test.ins.operand_count_visible!=2 ||
        (compared_input(load,test)==ZYDIS_REGISTER_NONE && (nested || !compared_pointer(load,test)))) return false;
    const auto branch=std::next(cmp);
    if (branch==code.ops.end() || branch->second.incoming ||
        (image.project && (!image.project->comment(cmp->first).empty() || !image.project->label(cmp->first).empty())))
        return false;
    --budget;
    return dead_after_branch(image,code,branch->first,reg);
}

// Track only the initial verified straight-line SysV block. Later blocks
// need a predecessor meet and are not eligible for this compact view.
struct EntryStackPrefix {
    std::int64_t sp=0;
    unsigned left=0;

    void step(FunctionBody &body,std::uint32_t ip,const FunctionOp &op) {
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        if (!left || op.incoming || op.non_branch_entry || op.no_return ||
            ins.stack_width!=64 || ins.address_width!=64 ||
            (ins.attributes&special_prefix) ||
            ins.meta.category==ZYDIS_CATEGORY_CALL || ins.meta.category==ZYDIS_CATEGORY_COND_BR ||
            ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR || ins.meta.category==ZYDIS_CATEGORY_RET) {
            left=0;
            return;
        }
        --left;
        const auto &dst=op.ops[0],&src=op.ops[1];
        // The stack writes of exact PUSH/POP and the explicit bounded
        // adjustment are known without redecoding hidden operands.
        if ((m==ZYDIS_MNEMONIC_PUSH || m==ZYDIS_MNEMONIC_POP) &&
            ins.operand_count_visible==1 && ins.operand_width==64 &&
            ((dst.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(dst.reg.value)>=0 &&
              dst.reg.value!=ZYDIS_REGISTER_RSP) ||
             (m==ZYDIS_MNEMONIC_PUSH && dst.type==ZYDIS_OPERAND_TYPE_IMMEDIATE))) {
            sp+=m==ZYDIS_MNEMONIC_PUSH ? -8 : 8;
        } else if ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) &&
                   ins.operand_count_visible==2 && dst.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                   dst.reg.value==ZYDIS_REGISTER_RSP && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            const auto amount=std::int64_t(static_cast<std::int32_t>(src.imm.value.u));
            sp+=m==ZYDIS_MNEMONIC_ADD ? amount : -amount;
        } else if (m!=ZYDIS_MNEMONIC_NOP && m!=ZYDIS_MNEMONIC_ENDBR64) {
            // This predicate certifies that no hidden data operand can
            // write SP. A partial explicit SP write is also a barrier.
            if (!visible_data(ins) || terminal(op)) {
                left=0;
                return;
            }
            for (unsigned i=0;i<ins.operand_count_visible;++i) {
                const auto &v=op.ops[i];
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
                    enclosing64(v.reg.value)==ZYDIS_REGISTER_RSP) {
                    left=0;
                    return;
                }
            }
            if (sp && !op.names && ins.operand_count_visible==2 &&
                (m==ZYDIS_MNEMONIC_MOV || extending_move(m)) &&
                dst.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(dst.reg.value)>=0 &&
                frame_slot(src,ins.address_width) && src.mem.base==ZYDIS_REGISTER_RSP &&
                src.actions==ZYDIS_OPERAND_ACTION_READ &&
                (src.size==8 || src.size==16 || src.size==32 || src.size==64) &&
                body.entry_stack_reads.size()<8) {
                const auto offset=sp+src.mem.disp.value;
                if (offset>=8 && offset<=4096)
                    body.entry_stack_reads.push_back({ip,static_cast<std::int32_t>(offset)});
            }
        }
        if (sp>0 || sp<-(1<<20)) left=0;
    }
};

FunctionBody plan_body(const Image &image,FunctionCode &code,std::uint32_t entry,bool explain,
                       std::optional<std::uint32_t> continuation = {},const CallWindow *view=nullptr) {
    FunctionBody body;
    bool wrap_edge=false;
    std::uint32_t before_entry=0;
    if (code.ops.begin()->first<entry) {
        const auto first=code.ops.find(entry);
        if (first!=code.ops.end()) {
            body.split_entry=entry;
            const auto &[prev,op]=*std::prev(first);
            before_entry=prev;
            wrap_edge=std::uint64_t(prev)+op.ins.length==entry && !terminal(op);
            // A fall-through into the primary entry becomes a jump after
            // rotation. Keep its landing label and separate incoming state.
            if (wrap_edge) ++first->second.incoming;
        }
    }
    analyze_flags(image,code);
    auto noise=image.legacy_text ? std::unordered_set<std::uint32_t>{} : display::compiler_noise(image,code);
    // A verified sequence is indivisible. Preserve it in full if a user
    // annotated a member or a structural pass already owns a boundary.
    if (std::ranges::any_of(noise,[&](auto ip) {
        const auto &op=code.ops.at(ip);
        return op.guard || op.guard_end || op.loop_latch || op.loop_head || op.non_branch_entry ||
            (image.project && (!image.project->comment(ip).empty() || !image.project->label(ip).empty()));
    })) noise.clear();
    body.separate_views=shape_branches(image,code,entry,explain,noise);
    body.rows.reserve(code.ops.size());
    bool new_block = true, meaningful = false, in_guard = false, in_loop = false;
    std::size_t instruction_index=0;
    unsigned loaded_budget=128;
    const bool track_scalars=image.is_elf() && !image.project && !code.windowed && !code.fragment &&
                             !code.overlap && code.partial.empty();
    ScalarReads scalars;
    std::optional<CallFlags> select_proof;
    ZydisMnemonic stack_run = ZYDIS_MNEMONIC_INVALID;
    EntryStackPrefix entry_stack;
    if (explain && image.is_elf() && !image.project && !code.automatic_types && code.bound &&
        !code.inferred && !code.fragment && !code.windowed && !code.overlap && code.partial.empty() &&
        code.ops.begin()->first==entry) {
        if (const auto home=image.function_home(entry); home && home->first==entry && home->second==*code.bound)
            entry_stack.left=32;
    }
    auto append = [&](std::uint32_t ip, BodyRowKind kind, const FunctionOp *op, std::string text = {}) {
        body.rows.push_back({.rva = ip, .kind = kind, .indented = static_cast<std::uint8_t>(in_guard+in_loop),
                             .op = op, .text = std::move(text)});
    };
    auto literal = [&](std::uint32_t ip, std::string text) { append(ip, BodyRowKind::Text, nullptr, std::move(text)); };
    auto choice=[&](std::uint32_t ip,const FunctionOp &select,const FunctionOp *cmp) {
        if (!body.rows.empty() && body.rows.back().indented==static_cast<unsigned>(in_guard+in_loop) &&
            select_default(image,body.rows.back(),select,ip,cmp)) {
            auto &row=body.rows.back();
            row.kind=BodyRowKind::Select;
            row.op=&select;
            row.count=2;
            // CMP; MOV; CMOV is one contiguous expression. Retain the
            // comparison's address and any landing label on that first byte.
            if (!cmp && select.compare_back==2) {
                row.rva=std::prev(code.ops.find(row.rva))->first;
                row.count=3;
            }
        } else append(ip,BodyRowKind::Select,&select);
    };
    for (auto it = code.ops.begin(); it != code.ops.end(); ++it) {
        const auto &[ip, op] = *it;
        auto next = std::next(it);
        auto after = ip + op.ins.length;
        unsigned nops = 1;
        if (entry_stack.left) entry_stack.step(body,ip,op);
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_PUSH && op.ops[0].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
            body.has_immediate_push=true;
        if (op.ins.mnemonic == ZYDIS_MNEMONIC_NOP && !(op.ins.attributes & special_prefix)) {
            while (next != code.ops.end() && next->first == after && !next->second.incoming &&
                   next->second.ins.mnemonic == ZYDIS_MNEMONIC_NOP && !(next->second.ins.attributes & special_prefix)) {
                ++nops;
                if (entry_stack.left) entry_stack.step(body,next->first,next->second);
                after += next->second.ins.length;
                it = next++;
            }
        }
        const bool gap = next == code.ops.end() || next->first != after;
        if (gap) entry_stack.left=0;
        const bool label = op.incoming != 0;
        const bool head = new_block || label;
        if (track_scalars) scalars.step(it->second,head);
        new_block = gap || terminal(op) || op.ins.meta.category == ZYDIS_CATEGORY_COND_BR;
        if (head) {
            if (instruction_index%default_native_limit) body.assembly_anchor_cost+=anchor_cost(ip);
            stack_run = ZYDIS_MNEMONIC_INVALID;
        }
        instruction_index+=nops;
        if (noise.contains(ip)) {
            stack_run=ZYDIS_MNEMONIC_INVALID;
            continue;
        }
        if (op.guard_end) {
            in_guard = false;
            literal(wrap_edge && ip==entry ? before_entry : ip, "}");
        }
        if (wrap_edge && ip==entry) literal(before_entry,"goto L"+hex_rva(ip));
        if (label && !op.hide_label)
            literal(ip, "L" + hex_rva(ip) + ":");
        if (op.loop_head) {
            literal(ip, "do {");
            in_loop=true;
        }
        if (op.loop_latch) in_loop=false;
        const bool protected_row=label || op.loop_head || op.loop_latch || op.guard_end || op.non_branch_entry ||
            (image.project && (!image.project->label(ip).empty() || !image.project->comment(ip).empty()));
        if (op.folded || (!image.legacy_text && !protected_row && display::pure_register_self_move(op))) {
            stack_run = ZYDIS_MNEMONIC_INVALID;
            continue;
        }
        if (const auto table = (op.ins.mnemonic == ZYDIS_MNEMONIC_JMP && !op.direct) ?
                code.switches.find(ip) : code.switches.end(); table != code.switches.end()) {
            const auto &s = table->second;
            append(ip,BodyRowKind::SwitchPage,nullptr);
            for (auto first:s.case_pages) {
                append(ip,BodyRowKind::SwitchPage,nullptr);
                body.rows.back().first_case=first;
            }
            meaningful=true;
        } else if (!image.legacy_text && !protected_row && !gap && !in_guard &&
                   op.ins.mnemonic==ZYDIS_MNEMONIC_NOP && !(op.ins.attributes&special_prefix)) {
            stack_run=ZYDIS_MNEMONIC_INVALID;
        } else if (nops > 1) {
            literal(ip, "/* " + std::to_string(nops) + " NOPs, " + std::to_string(after - ip) + " bytes */");
            meaningful = true;
        } else if (op.ins.mnemonic==ZYDIS_MNEMONIC_NOP && !(op.ins.attributes & special_prefix)) {
            if (head || gap || in_guard || op.loop_head) literal(ip,"nop");
        } else if (op.compare_back && op.ins.meta.category!=ZYDIS_CATEGORY_COND_BR) {
            choice(ip,op,nullptr);
            meaningful=true;
        } else if (op.comparisons || op.tests_result || op.loop_latch || op.guard || op.compare_back || op.exit_import) {
            // Each comparison is immediately followed by its branch. The
            // first one is the evidence address for the whole condition.
            const auto first = op.pair!=FunctionOp::Single ? std::prev(it,2) :
                               op.comparisons ? std::prev(it, 2 * op.comparisons - 1) : it;
            if (op.comparisons && op.pair==FunctionOp::Single && !body.rows.empty() &&
                loaded_condition(image,code,body.rows.back(),first,loaded_budget)) {
                auto &rows=body.rows;
                if (rows.size()>=2 && !image.project && predicate_base(rows[rows.size()-2],rows.back())) {
                    rows.pop_back();
                    rows.back().kind=BodyRowKind::PointerLoad;
                }
                auto &row=rows.back();
                row.count=row.kind==BodyRowKind::PointerLoad ? 2 : 1;
                row.kind=BodyRowKind::LoadedCondition;
                if (op.loop_latch) row.indented=in_guard;
                row.op=&op;
            } else append(first->first, BodyRowKind::Condition, &op);
            in_guard = op.guard && !op.inline_guard;
            meaningful = true;
        } else if (can_lift(op,!gap && next->second.tests_result) ||
                   (!image.legacy_text && display::liftable_scalar(op))) {
            const auto m = op.ins.mnemonic;
            meaningful |= m != ZYDIS_MNEMONIC_RET;
            if (!gap && consumes_comparison(image,code,op,next,select_proof)) {
                choice(ip,next->second,&op);
                next->second.folded=true;
            } else if (m == ZYDIS_MNEMONIC_PUSH || m == ZYDIS_MNEMONIC_POP) {
                if (m == stack_run && !head && body.rows.back().count < 16)
                    ++body.rows.back().count;
                else
                    append(ip, BodyRowKind::Stack, &op);
                stack_run = gap ? ZYDIS_MNEMONIC_INVALID : m;
                if (!gap)
                    continue;
            } else if (!head && !body.rows.empty() && consumes_update(image,body.rows.back(),it)) {
                auto &row = body.rows.back();
                row.kind = BodyRowKind::Update;
                ++row.count;
                row.op = &op;
            } else if (const auto kind = !head && !body.rows.empty() && m == ZYDIS_MNEMONIC_MOV ?
                                         folded_copy(image,body.rows.back(), it, code.ops.end()) : std::nullopt) {
                auto &row = body.rows.back();
                row.kind = *kind;
                row.op = &op;
            } else {
                const bool compare = m == ZYDIS_MNEMONIC_CMP || m == ZYDIS_MNEMONIC_TEST;
                const bool register_compare = compare && op.ops[0].type == ZYDIS_OPERAND_TYPE_REGISTER &&
                    op.ops[1].type != ZYDIS_OPERAND_TYPE_MEMORY;
                if (register_compare && op.ins.cpu_flags && !(op.live_flags_after & written_flags(*op.ins.cpu_flags))) {
                    // Both operands are registers or an immediate. With no
                    // observable flags this comparison has no side effect.
                    meaningful = true;
                } else {
                    // A bare Jcc states the tested flags and target in one instruction.
                    // Keep this spelling when the condition could not be lifted.
                    const bool short_asm = compare || op.ins.meta.category == ZYDIS_CATEGORY_COND_BR ||
                                           (m == ZYDIS_MNEMONIC_CALL && op.direct);
                    append(ip, short_asm ? BodyRowKind::ShortAssembly : BodyRowKind::Statement, &op);
                }
            }
        } else if (vector_transfer(op)) {
            append(ip,BodyRowKind::Vector,&op);
            meaningful=true;
        } else if (!image.legacy_text && display::liftable_vector(image,op)) {
            append(ip,BodyRowKind::Statement,&op);
            meaningful=true;
        } else {
            body.inline_assembly = true;
            append(ip, BodyRowKind::Assembly, &op);
        }
        stack_run = ZYDIS_MNEMONIC_INVALID;
        if (!terminal(op) && gap && !(next==code.ops.end() && continuation==after))
            literal(it->first, "/* falls through to +0x" + hex_rva(after) + " */");
    }
    // A cold fragment can sort before the actual function entry.
    if (code.ops.begin()->first>=entry) structure_regions(image,code,body);
    if (!image.go_code(entry)) {
        fold_call_sites(image,code,body,entry,view);
        identify_results(image,code,body,entry);
        fold_transfers(image,code,body);
    }
    if (body.split_entry) {
        // Keep contiguous pieces intact. Existing folds use physical RVAs,
        // while explanation and pagination start at the primary entry.
        const auto pivot=std::find_if(body.rows.begin(),body.rows.end(),
                                      [&](const BodyRow &r){return r.rva>=entry;});
        std::rotate(body.rows.begin(),pivot,body.rows.end());
        body.prefer_assembly=false;
    }
    index_compact_rows(image,code,body);
    if (!meaningful && body.compact_rows.empty() && !body.prefer_assembly.has_value())
        body.prefer_assembly = true;
    if (!code.switches.empty()) body.prefer_assembly = false;
    return body;
}

const char *result_register(unsigned bits) {
    return bits==8 ? "al" : bits==16 ? "ax" : bits==32 ? "eax" : "rax";
}

std::string result_predicate(const FunctionOp &writer,ZydisMnemonic j,bool compact) {
    const auto name=reg(writer.ops[0].reg.value);
    if (j==ZYDIS_MNEMONIC_JZ || j==ZYDIS_MNEMONIC_JNZ) {
        if (compact) return j==ZYDIS_MNEMONIC_JZ ? "!"+name : name;
        return name+(j==ZYDIS_MNEMONIC_JZ ? " == 0" : " != 0");
    }
    if (j==ZYDIS_MNEMONIC_JS || j==ZYDIS_MNEMONIC_JNS)
        return "i"+std::to_string(writer.ops[0].size)+"("+name+")"+(j==ZYDIS_MNEMONIC_JS ? " < 0" : " >= 0");
    return flags_test(j);
}

// Build branch text only for the sampled or requested rows. All operands use
// their own instruction address, including RIP-relative loads inside a guard.
std::string flag_predicate(const Image &image,const FunctionCode &code,decltype(FunctionCode::ops)::const_iterator branch,
                           ZydisMnemonic j,bool compact) {
    const auto *flags=flags_test(j);
    if (branch==code.ops.begin() || branch->second.incoming) return flags;
    const auto prior=std::prev(branch);
    const auto &[ip,writer]=*prior;
    const auto m=writer.ins.mnemonic;
    if (ip+writer.ins.length!=branch->first || (writer.ins.attributes&special_prefix)) return flags;
    // If other code still observes flags, keep the comparison itself.
    // Only repeat pure register expressions, never side effects or loads.
    if ((m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST) &&
        writer.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
        (writer.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER || writer.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) &&
        comparison_supported(writer,j)) return predicate(image,prior,j,compact);
    if (!result_sets_zero_sign(writer.ins,writer.ops)) {
        if (compact && (writer.direct || preserves_comparison(writer))) {
            auto expr=earlier_comparison(image,code,branch,j);
            if (!expr.empty()) return expr;
        }
        return flags;
    }
    return result_predicate(writer,j,compact);
}

std::string render_condition(const Image &image, const FunctionCode &code, const BodyRow &row, bool compact,
                             ConditionInput input={},bool expression=false) {
    const auto &op = *row.op;
    auto it = code.ops.find(row.rva);
    if (row.kind==BodyRowKind::LoadedCondition) {
        std::string base;
        if (row.count==2) {
            const auto &pointer=(it++)->second;
            base=value(image,row.rva,pointer,pointer.ops[1],compact ? 64 : 0);
        }
        const auto ip=it->first;
        const auto &load=(it++)->second;
        input.reg=compared_input(load,it->second);
        if (input.reg==ZYDIS_REGISTER_NONE) {
            input.reg=load.ops[0].reg.value;
            input.base=true;
            input.text=value(image,row.rva,load,load.ops[1],compact ? 64 : 0);
        } else {
            input.text=row.keep_effect ? "("+format_statement(image,ip,load,true,false,true)+")" :
                       input.reg==load.ops[0].reg.value ? move_input(image,ip,load,compact,false,base) :
                       value(image,ip,load,load.ops[1],0,base);
            if (load.names) input.byte=load.names->byte;
        }
    }
    const bool latch=(op.loop_latch && row.region==RegionForm::None) ||
                     row.region==RegionForm::Latch || row.region==RegionForm::LatchUnless;
    const bool loop=row.region==RegionForm::While || row.region==RegionForm::WhileTaken;
    const bool guard=(op.guard && row.region==RegionForm::None) ||
                     row.region==RegionForm::If || row.region==RegionForm::While ||
                     row.region==RegionForm::BreakUnless || row.region==RegionForm::LatchUnless;
    std::string result = expression ? "" : latch ? "} while (" : loop ? "while (" :
                         row.region==RegionForm::ElseIf ? "} else if (" : "if (";
    if (row.kind==BodyRowKind::FlagCondition && row.count==1) {
        const auto j=guard ? opposite(op.ins.mnemonic) : op.ins.mnemonic;
        result+=j==captured_test(op.ins.mnemonic) ? "cond" : "!cond";
        ++it;
    } else if (row.kind==BodyRowKind::FlagCondition) {
        const auto j=guard ? opposite(op.ins.mnemonic) : op.ins.mnemonic;
        // Adjacent pairs are anchored at their writer. A delayed test
        // retains the branch PC, with independent rows still before it.
        const auto source=row.count==2 ? it++ : std::prev(it,row.count-1);
        const auto &writer=source->second;
        if (!compact && row.keep_effect && input.reg!=ZYDIS_REGISTER_NONE)
            result+=input.text+";"+flags_test(j);
        else if (row.keep_effect) result+=format_statement(image,source->first,writer,true,false,true)+";"+flags_test(j);
        else if (result_sets_zero_sign(writer.ins,writer.ops))
            result+=result_predicate(writer,j,true);
        else if (branch_comparison(writer,j)) result+=predicate(image,source,j,true);
        else result+=store_predicate(image,source->first,writer,j,true,true);
        ++it;
    } else if (op.compare_back) {
        result+=predicate(image,std::prev(it,op.compare_back),
                          guard ? opposite(op.ins.mnemonic) : op.ins.mnemonic,compact);
        ++it;
    } else if (!op.comparisons) {
        result+=flag_predicate(image,code,it,guard ? opposite(op.ins.mnemonic) : op.ins.mnemonic,compact);
        ++it;
    } else if (op.pair!=FunctionOp::Single) {
        const auto cmp=it++;
        const auto a=float_outcomes((it++)->second.ins.mnemonic);
        const auto b=float_outcomes((it++)->second.ins.mnemonic);
        const auto outcomes=combined_outcomes(a,b,op.pair);
        result+=float_condition(image,cmp->first,cmp->second,guard ? outcomes^15u : outcomes);
    }
    unsigned compared=0;
    if (compact && op.comparisons>1 && input.reg==ZYDIS_REGISTER_NONE && !image.project) {
        IntegerChoices<4> choices;
        std::string expr[2];
        if (choices.append(code,row) && choices.render(expr)) {
            result+=expr[!guard];
            compared=op.comparisons;
            std::advance(it,2*compared);
        }
    }
    for (unsigned i = compared; i < op.comparisons && op.pair==FunctionOp::Single; ++i) {
        const auto cmp = it++;
        const auto branch = (it++)->second.ins.mnemonic;
        if (i)
            result += guard ? " && " : " || ";
        result += predicate(image, cmp, guard ? opposite(branch) : branch, compact || row.keep_effect,0,
                            !i && input.reg!=ZYDIS_REGISTER_NONE ? &input : nullptr);
    }
    if (expression) return result;
    if (latch)
        return result + (compact ? ")" : ");");
    result += ") ";
    if (compact && row.has_action()) return result;
    if (op.inline_guard) {
        if (it->second.ins.mnemonic==ZYDIS_MNEMONIC_INT3) return result+(compact ? "int3" : "int3;");
        result += statement(image,it->first,it->second,compact);
        append_transfer(code.transfers,it->first,result);
        if (it->second.no_return && it->second.ins.meta.category==ZYDIS_CATEGORY_CALL)
            result+=compact ? " [noreturn]" : " /* noreturn */";
        return result;
    }
    if (compact && op.exit_import) {
        const auto name=exit_import_label(image,op.exit_import);
        if (!name.empty()) return result+name+" via +0x"+hex_rva(*op.direct);
    }
    if (compact && row.bare_exit) return result+"ret";
    if (compact && row.result_bits) return result+"return "+result_register(row.result_bits);
    if (row.region==RegionForm::BreakIf || row.region==RegionForm::BreakUnless)
        return result+(compact ? "break" : "break;");
    if (row.region==RegionForm::ContinueIf) return result+"continue";
    return result + (guard || loop || row.region==RegionForm::Taken || row.region==RegionForm::ElseIf ?
                     "{" : transfer(op, compact));
}

std::string render_select(const Image &image,const FunctionCode &code,const BodyRow &row,bool compact,
                          const FunctionBody::OrderedOperand *prior) {
    const auto &select=*row.op;
    const auto first=code.ops.find(row.rva);
    const auto anchor=std::next(first,row.count-1);
    const auto cmp=select.compare_back ? std::prev(anchor,select.compare_back) : anchor;
    const auto &writer=cmp->second;
    const auto ip=select.compare_back ? anchor->first : cmp->first+writer.ins.length;
    const auto branch=branch_for_select(select.ins.mnemonic);
    const auto dst=value(image,ip,select,select.ops[0]);
    const auto assignment=row.result_bits ? "return " : dst+(compact ? "=" : " = ");
    const std::string end=compact ? "" : ";";
    if (select.ins.meta.category==ZYDIS_CATEGORY_SETCC) {
        if (compact) {
            auto test=memory_order_test(image,cmp->first,writer,branch);
            if (!test.empty()) return assignment+test;
        }
        // A branch accepts any nonzero input. SETNZ instead writes the
        // byte 0 or 1, even when the tested value is a mask or a pointer.
        const bool truth=!image.legacy_text && branch==ZYDIS_MNEMONIC_JNZ &&
            (writer.ins.mnemonic==ZYDIS_MNEMONIC_TEST ||
             (writer.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !writer.ops[1].imm.value.u));
        return assignment+(truth ? "bool(" : "(")+predicate(image,cmp,branch,false)+")"+end;
    }
    const auto src=reg(select.ops[1].reg.value);
    const auto seed=row.count==3 ? std::next(first) : first;
    const auto other=prior ? prior->text : row.count==1 ? dst :
        value(image,seed->first,seed->second,seed->second.ops[1]);
    if (writer.ins.mnemonic==ZYDIS_MNEMONIC_CMP && writer.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
        writer.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER) {
        auto bound=register_extremum(branch,writer.ops[0].size,reg(writer.ops[0].reg.value),
                                     reg(writer.ops[1].reg.value),src,other);
        if (bound) return assignment+*bound+end;
    }
    return assignment+"("+predicate(image,cmp,branch,compact,select.ops[0].size)+" ? "+src+" : "+other+")"+end;
}

std::string render_result(const Image &image,const BodyRow &row,bool compact) {
    const auto &op=*row.op;
    const auto bits=row.result_bits;
    const auto m=op.ins.mnemonic;
    std::string expr;
    if (m==ZYDIS_MNEMONIC_RET || m==ZYDIS_MNEMONIC_JMP)
        expr=result_register(bits);
    else if (m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) expr="0";
    else {
        const auto &src=op.ops[1];
        const auto dest=op.ops[0].size;
        const bool extending=m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD || m==ZYDIS_MNEMONIC_MOVZX;
        if (m==ZYDIS_MNEMONIC_LEA) expr=location(image,row.rva,op,src,false);
        else expr=value(image,row.rva,op,src);
        if (extending && bits>src.size)
            expr=std::string(m==ZYDIS_MNEMONIC_MOVZX ? "u" : "i")+std::to_string(src.size)+"("+expr+")";
        // Preserve the width of the actual read. A narrow return can
        // truncate a wider load. An EAX write zero-extends even MOVSX.
        const auto keep=std::min<unsigned>(dest,bits);
        const bool literal=src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && keep<64 &&
                           src.imm.value.u<(std::uint64_t{1}<<keep);
        if (!literal && ((bits<dest && (!extending || bits<src.size)) || (bits==64 && dest==32) ||
                         (m==ZYDIS_MNEMONIC_LEA && op.ins.address_width>keep)))
            expr="u"+std::to_string(keep)+"("+expr+")";
    }
    return "return "+expr+(compact ? "" : ";");
}

// Bitwise operations on two XMM registers have identical 128-bit effects
// for integer, single and double precision encodings. ANDN inverts the
// destination, even when both operands name the same register.
char vector_logic(ZydisMnemonic m) {
    switch (m) {
    case ZYDIS_MNEMONIC_ANDPS: case ZYDIS_MNEMONIC_ANDPD: case ZYDIS_MNEMONIC_PAND: return '&';
    case ZYDIS_MNEMONIC_ANDNPS: case ZYDIS_MNEMONIC_ANDNPD: case ZYDIS_MNEMONIC_PANDN: return '~';
    case ZYDIS_MNEMONIC_ORPS: case ZYDIS_MNEMONIC_ORPD: case ZYDIS_MNEMONIC_POR: return '|';
    case ZYDIS_MNEMONIC_XORPS: case ZYDIS_MNEMONIC_XORPD: case ZYDIS_MNEMONIC_PXOR: return '^';
    default: return 0;
    }
}

bool interleaves_dwords(ZydisMnemonic m) {
    return m==ZYDIS_MNEMONIC_UNPCKLPS || m==ZYDIS_MNEMONIC_PUNPCKLDQ;
}

char packed_update(ZydisMnemonic m) {
    switch (m) {
    case ZYDIS_MNEMONIC_ADDPS: case ZYDIS_MNEMONIC_ADDPD: return '+';
    case ZYDIS_MNEMONIC_SUBPS: case ZYDIS_MNEMONIC_SUBPD: return '-';
    case ZYDIS_MNEMONIC_MULPS: case ZYDIS_MNEMONIC_MULPD: return '*';
    case ZYDIS_MNEMONIC_DIVPS: case ZYDIS_MNEMONIC_DIVPD: return '/';
    default: return 0;
    }
}

// xyzw name four 32-bit lanes from low to high. Read every component
// from the original registers. MOVQ after a shuffle clears the upper
// half, whereas MOVLHPS can also use the newly shuffled pair as input.
std::string lane_order(const FunctionOp &op,const FunctionOp *prior) {
    const auto m=op.ins.mnemonic;
    const bool tail=m==ZYDIS_MNEMONIC_MOVQ || m==ZYDIS_MNEMONIC_MOVLHPS;
    const auto &mix=tail ? *prior : op;
    const auto dst=reg(op.ops[0].reg.value);
    const auto a=prior && !tail ? reg(prior->ops[1].reg.value) : dst;
    const auto b=mix.ops[1].reg.value==op.ops[0].reg.value ? a : reg(mix.ops[1].reg.value);
    if (interleaves_dwords(mix.ins.mnemonic)) {
        const auto lo=a+".x,"+b+".x";
        auto hi=a+".y,"+b+".y";
        if (m==ZYDIS_MNEMONIC_MOVQ) hi="0,0";
        if (m==ZYDIS_MNEMONIC_MOVLHPS)
            hi=op.ops[1].reg.value==op.ops[0].reg.value ? lo : reg(op.ops[1].reg.value)+".xy";
        return dst+"={"+lo+","+hi+"}";
    }
    const auto mask=mix.ops[2].imm.value.u;
    auto lane=[&](unsigned n){return "xyzw"[(mask>>(2*n))&3];};
    if (tail) return dst+"={"+a+"."+lane(0)+","+a+"."+lane(1)+",0,0}";
    if (a==b) return dst+"="+a+"."+lane(0)+lane(1)+lane(2)+lane(3);
    return dst+"={"+a+"."+lane(0)+lane(1)+","+b+"."+lane(2)+lane(3)+"}";
}

std::string vector_expression(const Image &image,const FunctionCode &code,const BodyRow &row) {
    const auto &op=*row.op;
    const auto m=op.ins.mnemonic;
    const auto &dst=op.ops[0],&src=op.ops[1];
    if (m==ZYDIS_MNEMONIC_MOVLPS || m==ZYDIS_MNEMONIC_MOVLPD) {
        auto half=[&](const auto &arg) {
            return xmm_operand(arg) ? reg(arg.reg.value)+".lo64" : value(image,row.rva,op,arg,64);
        };
        return half(dst)+"="+half(src);
    }
    auto a=reg(dst.reg.value);
    if (m==ZYDIS_MNEMONIC_CMPSS || m==ZYDIS_MNEMONIC_CMPSD) {
        // Legacy scalar compares only write the low mask. The eight
        // predicates distinguish ordered and unordered outcomes.
        constexpr unsigned outcomes[]={2,1,3,8,13,14,12,7};
        const unsigned bits=m==ZYDIS_MNEMONIC_CMPSS ? 32 : 64;
        auto test=float_condition(image,row.rva,op,outcomes[op.ops[2].imm.value.u],bits);
        return a+".lo"+std::to_string(bits)+"=-("+test+")";
    }
    const auto *prior=row.count==2 ? &code.ops.find(row.rva)->second : nullptr;
    if (m==ZYDIS_MNEMONIC_SHUFPS || interleaves_dwords(m) || m==ZYDIS_MNEMONIC_MOVQ ||
        (m==ZYDIS_MNEMONIC_MOVLHPS && prior)) return lane_order(op,prior);
    const auto b=reg(src.reg.value);
    if (const auto symbol=packed_update(m)) {
        const auto dst=a+(src.element_size==32 ? ".f32x4" : ".f64x2");
        if (!prior) return dst+symbol+"="+b;
        const auto left=reg(prior->ops[1].reg.value);
        return dst+"="+left+symbol+(a==b ? left : b);
    }
    if (prior) {
        const auto &other=prior->ops[1];
        if (const auto symbol=scalar_update(m)) {
            const auto bits=src.element_size;
            const auto left=scalar_value(image,row.rva,*prior,other,bits);
            const auto right=a==b ? left : b+(bits==32 ? ".f32" : ".f64");
            const auto expr=left+symbol+right;
            if (other.type==ZYDIS_OPERAND_TYPE_MEMORY) return a+"={"+expr+"}";
            if (prior->ins.mnemonic==ZYDIS_MNEMONIC_MOVSS || prior->ins.mnemonic==ZYDIS_MNEMONIC_MOVSD)
                return a+(bits==32 ? ".f32=" : ".f64=")+expr;
            return a+"={"+expr+","+reg(other.reg.value)+(bits==32 ? ".yzw}" : ".hi64}");
        }
        if (vector_logic(m)=='|') return a+"=(~"+a+"&"+reg(other.reg.value)+")|"+b;
        // The initializer zeroes the remaining lanes. Keep the actual
        // conversion intrinsic, including its machine rounding mode.
        const auto arg=m==ZYDIS_MNEMONIC_CVTSS2SD ? b+".f32" : m==ZYDIS_MNEMONIC_CVTSD2SS ? b+".f64" : b;
        return a+"={"+ZydisMnemonicGetString(m)+"("+arg+")}";
    }
    if (m==ZYDIS_MNEMONIC_MOVHLPS) return a+".lo64="+b+".hi64";
    if (m==ZYDIS_MNEMONIC_MOVLHPS || m==ZYDIS_MNEMONIC_UNPCKLPD) return a+".hi64="+b+".lo64";
    const auto symbol=vector_logic(m);
    return symbol=='~' ? a+"=~"+a+"&"+b : a+symbol+"="+b;
}

// A printable number could be a mask or an arithmetic constant. Change
// the spelling of a register definition only if the first use actually
// writes every byte to memory, with no alternative entry on the way.
bool stored_verbatim(const Image &image,const FunctionCode &code,std::uint32_t ip,const FunctionOp &seed) {
    auto it=code.ops.find(ip);
    if (it==code.ops.end() || &it->second!=&seed) return false;
    const auto &dst=seed.ops[0];
    const auto reg=full_register(dst.reg.value);
    if (reg<ZYDIS_REGISTER_RAX || reg>ZYDIS_REGISTER_R15 || reg==ZYDIS_REGISTER_RSP) return false;
    auto next=ip+seed.ins.length;
    ZydisDecodedOperand scratch[ZYDIS_MAX_OPERAND_COUNT];
    for (unsigned n=0;n<16 && ++it!=code.ops.end();++n) {
        const auto &[at,op]=*it;
        const auto &ins=op.ins;
        if (at!=next || op.incoming || op.non_branch_entry || op.remote_label || op.no_return ||
            ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE || terminal_instruction(ins,image.pe.subsystem)) break;
        next+=ins.length;
        if (ins.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
        if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && ins.operand_count_visible==2 &&
            op.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY && op.ops[0].size==dst.size &&
            op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[1].reg.value==dst.reg.value &&
            !uses_address(op.ops[0],reg)) return true;
        const auto args=data_operands(image,at,op,scratch);
        if (!args.data()) break;
        for (const auto &a:args)
            if ((a.type==ZYDIS_OPERAND_TYPE_REGISTER && full_register(a.reg.value)==reg) ||
                uses_address(a,reg)) return false;
    }
    return false;
}

std::string stored_literal(const Image &image,const FunctionCode &code,const BodyRow &row) {
    const auto &op=*row.op;
    if (op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || op.ins.operand_count_visible!=2 ||
        op.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || op.ops[1].imm.is_relative ||
        op.names || image.project || row.result_bits) return {};
    const auto &dst=op.ops[0];
    auto text=byte_literal(op.ops[1].imm.value.u,dst.size);
    if (text.empty()) return {};
    if (dst.type!=ZYDIS_OPERAND_TYPE_MEMORY && (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        !stored_verbatim(image,code,row.rva,op))) return {};
    const auto lhs=value(image,row.rva,op,dst);
    if (lhs.empty()) return {};
    return lhs+'='+text;
}

// A list gives starting offsets in execution order. Register widths
// supply the stride, including implicit zero extension of 32-bit loads.
std::string move_list(const Image &image,const FunctionCode &code,const BodyRow &row,
                      std::optional<std::pair<std::int32_t,std::int32_t>> entry_slots={}) {
    auto it=code.ops.find(row.rva);
    // Keep the operand widths and execution order on a shared row.
    if (row.op->ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && row.op->ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER) {
        std::string text;
        text.reserve(9*row.count);
        for (unsigned i=0;i<row.count;++i,++it) {
            if (i) text+=',';
            text+=ZydisRegisterGetString(it->second.ops[0].reg.value);
            text+='=';
            text+=ZydisRegisterGetString(it->second.ops[1].reg.value);
        }
        return text;
    }
    const unsigned m=row.op->ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY ? 0 : 1;
    const auto &mem=row.op->ops[m].mem;
    std::string values;
    bool literals=false;
    for (unsigned i=0;i<row.count;++i) {
        if (i) { ++it; values+=','; }
        const auto &v=it->second.ops[1-m];
        if (v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            literals=true;
            auto bytes=byte_literal(v.imm.value.u,row.op->ops[m].size);
            values+=bytes.empty() ? value(image,it->first,it->second,v) : bytes;
        } else values+=ZydisRegisterGetString(v.reg.value);
    }
    auto slots="["+reg(mem.base)+(mem.disp.value<0 ? "" : "+")+std::to_string(mem.disp.value)+
               ".."+std::to_string(it->second.ops[m].mem.disp.value)+"]";
    if (entry_slots) slots="[entry_rsp+"+std::to_string(entry_slots->first)+
                             ".."+std::to_string(entry_slots->second)+"]";
    if (!image.legacy_text) {
        const auto from=entry_slots ? entry_slots->first : mem.disp.value;
        const auto to=entry_slots ? entry_slots->second : it->second.ops[m].mem.disp.value;
        slots="["+(entry_slots ? std::string("entry_rsp") : reg(mem.base))+
              (from ? display::hex_offset(from) : "+$0")+".."+display::hex_offset(to,false)+"]";
    }
    if (literals) slots="mem"+std::to_string(row.op->ops[m].size)+slots;
    return m ? values+"="+slots : slots+"="+values;
}

// The original MoveList fixes the order and width of its physical reads.
// Rebase only a whole list of exact, already-proved entry-stack reads.
std::optional<std::pair<std::int32_t,std::int32_t>> entry_move_list(
    const FunctionCode &code,const FunctionBody &body,const BodyRow &row) {
    if (row.count<3 || row.count>8 || body.entry_stack_reads.size()<row.count) return {};
    auto it=code.ops.find(row.rva);
    if (it==code.ops.end() || row.op!=&it->second) return {};
    std::pair<std::int32_t,std::int32_t> slots{};
    std::int64_t base_delta=0;
    unsigned width=0;
    auto pc=std::uint64_t(row.rva);
    for (unsigned i=0;i<row.count;++i,++it) {
        if (it==code.ops.end() || it->first!=pc) return {};
        const auto &op=it->second;
        if (op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || op.names || op.ins.operand_count_visible!=2)
            return {};
        const auto &dst=op.ops[0],&src=op.ops[1];
        if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || !frame_slot(src,op.ins.address_width) ||
            src.mem.base!=ZYDIS_REGISTER_RSP || src.actions!=ZYDIS_OPERAND_ACTION_READ ||
            src.size!=dst.size || (src.size!=32 && src.size!=64)) return {};
        const auto read=std::ranges::find_if(body.entry_stack_reads,[&](const auto &read) { return read.rva==it->first; });
        if (read==body.entry_stack_reads.end()) return {};
        if (!i) {
            slots.first=read->offset;
            base_delta=std::int64_t(read->offset)-src.mem.disp.value;
            width=src.size;
        }
        if (src.size!=width || src.mem.disp.value+base_delta!=read->offset) return {};
        slots.second=read->offset;
        pc+=op.ins.length;
    }
    return slots;
}

// An expanded switch has eight runs per row. In explain, adjacent
// rows with shared destinations can use one alias list. Decide the
// boundaries once, independently of the requested page size or skip.
constexpr unsigned switch_rows=4, switch_runs=8;
static_assert(switch_rows*switch_runs<=32); // render_row's alias mask
const std::string &render_row(const Image &image, const FunctionCode &code, FunctionBody &body, BodyRow &row,
                              bool compact,FocusedCall *focus=nullptr) {
    if (row.kind==BodyRowKind::SwitchPage) {
        const auto &table=code.switches.at(row.rva);
        const bool group=compact && !table.possible();
        if (!row.text.empty() && row.compact==group) return row.text;
        row.compact=group;
        row.text.clear();
        std::size_t i=row.first_case;
        if (!i) row.text=std::string(table.possible() ? "possible targets (" : "switch (")+
                          table.selector+" at +0x"+hex_rva(table.compare)+") { ";
        // The ordered view always uses exactly one original row.
        const unsigned limit=switch_runs*(group ? row.compact_count : 1u);
        struct Run { std::size_t first,last; std::uint32_t target; };
        Run runs[switch_runs*switch_rows];
        unsigned count=0;
        while (i<table.targets.size() && count<limit) {
            const auto first=i++;
            while (i<table.targets.size() && table.targets[i]==table.targets[first]) ++i;
            runs[count++]={first,i-1,table.targets[first]};
        }
        unsigned used=0;
        for (unsigned j=0;j<count;++j) {
            if (used&(1u<<j)) continue;
            const auto target=runs[j].target;
            unsigned aliases=0;
            if (group) {
                for (auto k=j+1;k<count;++k)
                    if (runs[k].target==target) aliases|=1u<<k;
            }
            used|=aliases;
            if (aliases) row.text+='[';
            for (auto k=j;k<count;++k) {
                if (k!=j && !(aliases&(1u<<k))) continue;
                if (k!=j) row.text+=',';
                row.text+=std::to_string(runs[k].first);
                if (runs[k].last>runs[k].first) row.text+=".."+std::to_string(runs[k].last);
            }
            if (aliases) row.text+=']';
            row.text+=":+0x"+hex_rva(target)+", ";
        }
        if (i==table.targets.size()) {
            if (table.otherwise) row.text+="default:+0x"+hex_rva(*table.otherwise);
            else row.text.resize(row.text.size()-2);
            row.text+=" }";
        }
        return row.text;
    }
    if (row.kind==BodyRowKind::Expression) return row.text;
    if (row.kind != BodyRowKind::Text && (row.text.empty() || row.compact != compact)) {
        row.compact = compact;
        if (compact && row.compact_count > 1 && row.kind!=BodyRowKind::CallSetup) {
            const auto first = code.ops.find(row.rva);
            const auto &[ip, last] = *std::next(first, row.compact_count - 1);
            const auto &op = *row.op;
            if (row.kind==BodyRowKind::Vector && op.ins.mnemonic==ZYDIS_MNEMONIC_MOVQ) {
                row.text=vector_lanes(image,row.rva,op,ip,last);
            } else if (row.kind==BodyRowKind::Statement && row.compact_count==2 &&
                       last.ins.mnemonic==ZYDIS_MNEMONIC_MOV && op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER) {
                auto source=stored_literal(image,code,row);
                if (source.empty()) source=statement(image,row.rva,op,true);
                row.text=value(image,ip,last,last.ops[0],last.ops[1].size)+"="+source;
            } else if (row.kind==BodyRowKind::Statement && op.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY) {
                row.text=value(image,row.rva,op,op.ops[0])+".."+value(image,ip,last,last.ops[0],last.ops[0].size)+
                         "="+value(image,row.rva,op,op.ops[1]);
            } else if (row.kind==BodyRowKind::Statement && row.compact_count>2) {
                row.text="repeat "+std::to_string(row.compact_count)+" { "+statement(image,row.rva,op,true)+" }";
            } else if (row.kind == BodyRowKind::Statement) {
                row.text = reg(last.ops[0].reg.value) + compound_operator(last.ins.mnemonic) + "=" +
                           value(image, row.rva, op, op.ops[1], last.ops[0].size);
            } else {
                const int m = op.ops[0].type == ZYDIS_OPERAND_TYPE_MEMORY ? 0 : 1;
                const auto memory = value(image, row.rva, op, op.ops[m], op.ops[m].size) + ".." +
                                    value(image, ip, last, last.ops[m], last.ops[m].size);
                auto regs = reg(op.ops[1 - m].reg.value);
                if (op.ops[1-m].reg.value!=last.ops[1-m].reg.value) regs+=".."+reg(last.ops[1-m].reg.value);
                row.text = std::string(ZydisMnemonicGetString(op.ins.mnemonic)) + " " +
                           (m == 0 ? memory + "," + regs : regs + "," + memory);
            }
        } else if (row.kind == BodyRowKind::Condition || row.kind==BodyRowKind::LoadedCondition ||
                   row.kind==BodyRowKind::FlagCondition ||
                   (compact && row.kind==BodyRowKind::ShortAssembly && row.compact_exit())) {
            ConditionInput input;
            if (!compact) {
                const auto found=body.ordered_operands.find(row.rva);
                if (found!=body.ordered_operands.end()) input={found->second.reg,found->second.text};
            }
            row.text = render_condition(image,code,row,compact,std::move(input));
            if (compact && row.has_action()) {
                auto &action=body.compact_at(row.inline_action-1);
                if (focus && (action.kind==BodyRowKind::CallSetup || action.kind==BodyRowKind::ForwardCall)) {
                    // Both rows are cached separately. Neither shared
                    // spelling may depend on the selected machine site.
                    auto local=action;
                    local.text.clear();
                    render_row(image,code,body,local,true,focus);
                    focus->inline_call=std::move(local.text);
                    row.text+=focus->inline_call;
                } else row.text+=render_row(image,code,body,action,true);
            }
        } else if (compact && row.kind==BodyRowKind::Statement && row.compact_exit() &&
                   row.op->ins.mnemonic==ZYDIS_MNEMONIC_JMP && row.inline_action) {
            row.text=render_row(image,code,body,body.compact_at(row.inline_action-1),true);
        } else if (compact && row.bare_exit) {
            row.text="ret";
        } else if (row.kind==BodyRowKind::Select) {
            const auto prior=body.ordered_operands.find(row.rva);
            row.text=render_select(image,code,row,compact,
                compact || prior==body.ordered_operands.end() ? nullptr : &prior->second);
        } else if (row.kind == BodyRowKind::Stack) {
            row.text = stack_text(code, row, compact || !image.legacy_text);
            if (!compact && !image.legacy_text) {
                row.text[row.text.find(' ')]='(';
                row.text+=");";
            }
        } else if (row.kind == BodyRowKind::Copy || row.kind == BodyRowKind::PointerLoad) {
            const auto &first = code.ops.find(row.rva)->second;
            const auto &op = *row.op;
            const auto ip = row.rva + first.ins.length;
            const bool pointer = row.kind == BodyRowKind::PointerLoad;
            const auto &dst = op.ops[0], &src = first.ops[1];
            const auto m=pointer ? op.ins.mnemonic : first.ins.mnemonic;
            const bool cast=extending_move(m);
            const auto &input=pointer ? op.ops[1] : src;
            const auto bits=input.size;
            // The pointer is read first, once, with its own instruction PC.
            // Never infer the final access width from that 64-bit read.
            std::string base,lhs,rhs;
            if (pointer) base=value(image,row.rva,first,src,compact && !row.result_bits ? 64 : 0);
            if (pointer && dst.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                lhs=value(image,ip,op,dst,compact && input.type==ZYDIS_OPERAND_TYPE_REGISTER ? bits : 0,base);
                rhs=value(image,ip,op,input);
            } else {
                const auto lhs_width=compact && !pointer && src.type==ZYDIS_OPERAND_TYPE_REGISTER ? src.size : 0;
                lhs=value(image,ip,op,dst,lhs_width);
                if (m==ZYDIS_MNEMONIC_LEA) {
                    rhs=location(image,row.rva,first,src,false);
                    if (dst.size<first.ins.address_width) rhs="u32("+rhs+")";
                } else {
                    const bool named=op.names && !op.names->field.empty();
                    const unsigned implied=compact && !row.result_bits && (cast || !named) ? bits : 0;
                    rhs=pointer ? value(image,ip,op,input,implied,base) : value(image,row.rva,first,input,implied);
                    if (compact && !pointer && !image.project && m==ZYDIS_MNEMONIC_MOV &&
                        dst.type==ZYDIS_OPERAND_TYPE_MEMORY && input.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                        auto bytes=byte_literal(input.imm.value.u,dst.size);
                        if (!bytes.empty()) rhs=std::move(bytes);
                    }
                    if (cast) rhs=std::string(m==ZYDIS_MNEMONIC_MOVZX ? "u" : "i")+std::to_string(bits)+"("+rhs+")";
                }
            }
            row.text=(row.result_bits ? "return " : lhs+(compact || !image.legacy_text ? "=" : " = "))+rhs+(compact ? "" : ";");
        } else if (row.kind==BodyRowKind::MoveList) {
            row.text=move_list(image,code,row);
            if (!compact) row.text+=';';
        } else if (row.kind==BodyRowKind::CallSetup || row.kind==BodyRowKind::ForwardCall) {
            row.text=render_call_site(image,code,row,compact,statement,update_expression,false,{},true,focus);
        } else if (row.kind==BodyRowKind::FloatReturn) {
            row.text="return xmm0.f"+std::to_string(code.return_hint.floating_bits())+(compact ? "" : ";");
        } else if (row.kind==BodyRowKind::ReturnValue || (compact && row.kind==BodyRowKind::Statement && row.result_bits)) {
            row.text=render_result(image,row,compact);
        } else if (row.kind == BodyRowKind::Update) {
            if (row.result_bits) {
                // The assignment used to supply the truncation and the
                // width of memory terms. Preserve both after removing it.
                row.text="return u"+std::to_string(row.result_bits)+"("+
                         update_expression(image,code,row,false)+")"+(compact ? "" : ";");
            } else row.text=reg(row.op->ops[0].reg.value)+(compact || !image.legacy_text ? "=" : " = ")+
                            update_expression(image,code,row,compact)+(compact ? "" : ";");
        } else if (row.kind==BodyRowKind::Vector) {
            row.text=compact && (row.count==2 || !vector_transfer(*row.op)) ?
                vector_expression(image,code,row) : vector_statement(image,row.rva,*row.op,compact);
        } else if (compact && row.kind==BodyRowKind::ShortAssembly && row.op->linked() &&
                   row.op->direct && row.op->ins.meta.category==ZYDIS_CATEGORY_COND_BR) {
            row.text=std::string(ZydisMnemonicGetString(row.op->ins.mnemonic))+" L"+hex_rva(*row.op->direct);
        } else if (row.kind == BodyRowKind::Assembly ||
                   (compact && row.kind == BodyRowKind::ShortAssembly && !row.op->names)) {
            row.text = instruction_text(intel_decoder().formatter, image, row.rva, *row.op, compact,row.repeated_call);
        } else {
            if (compact && row.kind==BodyRowKind::Statement) row.text=stored_literal(image,code,row);
            else row.text.clear();
            if (row.text.empty()) row.text=format_statement(image,row.rva,*row.op,compact,row.repeated_call,true);
        }
        append_transfer(code.transfers,row.rva,row.text);
        if (row.op && row.op->no_return && row.op->ins.meta.category==ZYDIS_CATEGORY_CALL)
            row.text+=compact ? " [noreturn]" : " /* noreturn */";
        if (compact && row.compact_label) row.text.insert(0,"L"+hex_rva(row.rva)+": ");
    }
    return row.text;
}

bool relative_call(const FunctionOp &op) {
    const auto &ins=op.ins;
    return op.direct && ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
        ins.opcode_map==ZYDIS_OPCODE_MAP_DEFAULT && ins.opcode==0xe8 && ins.meta.category==ZYDIS_CATEGORY_CALL &&
        ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && ins.raw.imm[0].is_relative;
}

// A point query may also identify an ordinary import. Only complete
// listings supply a register proof. Never parse the displayed target.
bool selected_call(const Image &image,std::uint32_t ip,const FunctionOp &op,const TransferNotes *transfers=nullptr) {
    if (relative_call(op)) return true;
    if (op.direct || op.linked() || op.ins.mnemonic!=ZYDIS_MNEMONIC_CALL ||
        op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return false;
    if (image.sysv_abi()) return sysv_import_call(image,ip);
    if (transfers && op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER) {
        const auto proof=transfers->find(ip);
        return proof!=transfers->end() && proof->second.register_import;
    }
    return op.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY && op.ops[0].mem.base==ZYDIS_REGISTER_RIP &&
        !ordinary_import_target_name(image,ip,op.ins,op.ops[0]).empty();
}

// A recursive CALL can link to the current PE entry. Use the same
// machine-site check when folding its inputs and when opening its page.
bool direct_page_call(const Image &image,const FunctionCode &code,const FunctionOp &op) {
    return op.ins.length==5 && relative_call(op) &&
           (!op.linked() || (!image.symbols && *op.direct==code.ops.begin()->first));
}

// A register projection reads the machine state immediately after the
// call. A known automatic signature also permits a direct value when
// the caller reads exactly the declared width.
// Accept only a plain copy or a test that evaluates the call exactly once.
enum class Projection { Statement, Predicate, Operand };
std::string projected_call(const Image &image,const FunctionCode &code,const BodyRow &call,const BodyRow &use,
                           Projection kind,std::span<const std::string> inputs={},
                           std::uint32_t *projected_at=nullptr,FocusedCall *focus=nullptr) {
    using Kind=BodyRowKind;
    const bool expression=kind!=Projection::Statement;
    const auto &op=*call.op;
    if ((call.kind!=Kind::Statement && call.kind!=Kind::ShortAssembly &&
         call.kind!=Kind::CallSetup && call.kind!=Kind::ForwardCall) ||
        !op.direct || op.linked() || op.no_return || op.ins.length!=5 || !op.ins.raw.imm[0].is_relative ||
        op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || call.region!=RegionForm::None ||
        (call.preview_input && (!code.automatic_types || !code.operand_names.empty())) ||
        (call.compact_label && expression) || (!expression && call.indented!=use.indented) ||
        use.compact_label ||
        use.compact_count!=1 || (use.kind!=Kind::Statement && use.kind!=Kind::Condition &&
        (use.kind!=Kind::Assembly || !use.op || use.op->ins.mnemonic!=ZYDIS_MNEMONIC_XCHG))) return {};
    const auto it=code.ops.find(use.rva);
    if (it==code.ops.begin() || it==code.ops.end() || &std::prev(it)->second!=&op ||
        std::prev(it)->first+op.ins.length!=use.rva || use.rva==*op.direct ||
        code.transfers.contains(std::prev(it)->first) || code.transfers.contains(use.rva)) return {};
    const auto &read=it->second;
    if (read.incoming || read.names || read.ins.operand_count_visible!=2 ||
        (read.ins.attributes&special_prefix)) return {};
    const auto &a=read.ops[0],&b=read.ops[1];
    const bool swap=read.ins.mnemonic==ZYDIS_MNEMONIC_XCHG;
    const bool copy=use.kind==Kind::Statement || swap;
    const bool reverse=swap && a.type==ZYDIS_OPERAND_TYPE_REGISTER &&
        full_register(a.reg.value)==ZYDIS_REGISTER_RAX;
    const auto &destination=reverse ? b : a;
    const auto &source=copy && !reverse ? b : a;
    if (source.type!=ZYDIS_OPERAND_TYPE_REGISTER || full_register(source.reg.value)!=ZYDIS_REGISTER_RAX ||
        source.reg.value==ZYDIS_REGISTER_AH) return {};
    if (copy) {
        if ((!swap && read.ins.mnemonic!=ZYDIS_MNEMONIC_MOV) || use.region!=RegionForm::None || use.compact_exit() ||
            destination.type!=ZYDIS_OPERAND_TYPE_REGISTER || a.size!=b.size || a.size<32) return {};
        const auto dst=full_register(destination.reg.value);
        if (dst<=ZYDIS_REGISTER_RAX || dst>ZYDIS_REGISTER_R15 || dst==ZYDIS_REGISTER_RSP) return {};
        // A size-optimized result copy also writes the old destination
        // into RAX. Elide that half only after proving it is dead.
        if (swap && (expression || use.count!=1 || read.non_branch_entry || read.remote_label ||
            read.loop_head || read.guard_end || !dead_from(image,code,use.rva+read.ins.length,ZYDIS_REGISTER_RAX)))
            return {};
    } else {
        const auto &branch=*use.op;
        const auto m=branch.ins.mnemonic;
        if (branch.comparisons!=1 || branch.compare_back || branch.pair!=FunctionOp::Single ||
            branch.incoming || branch.loop_latch || use.has_action() ||
            (use.region!=RegionForm::None && use.region!=RegionForm::If && use.region!=RegionForm::Taken) ||
            (m!=ZYDIS_MNEMONIC_JZ && m!=ZYDIS_MNEMONIC_JNZ)) return {};
        if (branch.inline_guard) {
            const auto action=std::next(it,2);
            if (action==code.ops.end() || action->second.ins.mnemonic!=ZYDIS_MNEMONIC_MOV) return {};
        }
        if (read.ins.mnemonic==ZYDIS_MNEMONIC_TEST) {
            if (b.type!=ZYDIS_OPERAND_TYPE_REGISTER || b.reg.value!=a.reg.value) return {};
        } else if (read.ins.mnemonic!=ZYDIS_MNEMONIC_CMP || b.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return {};
    }
    const auto site=code.known_calls.find(std::prev(it)->first);
    const bool bound=site!=code.known_calls.end() && (site->second.count || site->second.observed);
    const bool inferred=bound && site->second.observed;
    if ((!inferred && call.count>3) || (inferred && !site->second.incomplete && !code.partial.empty())) return {};
    if (bound && ((!inferred && site->second.result_bits!=source.size) ||
        (call.kind!=Kind::CallSetup && call.kind!=Kind::ForwardCall))) return {};
    // A plain copy can keep the ordered setup to the left of the
    // result assignment. Never inject statements into a predicate.
    std::string setup;
    auto value=render_call_site(image,code,call,true,statement,update_expression,true,inputs,true,focus,
                                copy && !expression ? &setup : nullptr);
    std::string evidence;
    if (inferred && value.ends_with(" */")) {
        const auto comment=value.rfind(site->second.incomplete ? " /* in " : " /* +0x");
        if (comment!=value.npos) {
            evidence=value.substr(comment);
            value.resize(comment);
        }
    }
    const auto open=bound ? value.find('(') : 4;
    // A one-row replay keeps the projection already chosen for the
    // whole body. A longer frame address must not split off its use.
    const bool replay=focus && kind==Projection::Statement;
    // The compact pass already checks the entire condition against
    // its 80-character budget. A lower limit on just its operands can
    // split off the test as additional arguments are recovered.
    const auto limit=expression ? 88u : inferred && !copy ? 80u : 56u;
    // A physical-input annotation is printed on either form of
    // the call. Count the actual expression for a plain copy so
    // adding evidence cannot evict the register receiving the result.
    const bool annotated=copy && !expression && inferred && site->second.incomplete;
    if (!replay && setup.size()+value.size()+(annotated ? 0 : evidence.size())>limit) return {};
    if (open==value.npos ||
        !value.ends_with(')') || (!bound && !value.starts_with("call(")) ||
        (!inferred && value.find_first_of("();{}",open+1)!=value.size()-1)) return {};
    if (inferred) {
        // Nested widths and arithmetic are part of the observed arguments.
        // A second statement or invocation must remain outside the result.
        unsigned depth=1;
        for (std::size_t i=open+1;i<value.size();++i) {
            const auto c=value[i];
            if (c=='(') ++depth;
            else if (c==')') {
                --depth;
                if (!depth && i+1!=value.size()) return {};
            } else if (c==';' || c=='{' || c=='}') return {};
        }
        if (depth) return {};
    }
    if (bound && !inferred) {
        // A declared result is usable as a value only at the exact read
        // width. In particular testing EAX is not a test of a bool in AL.
        if (value.find('=')!=value.npos || (!copy && read.ins.mnemonic==ZYDIS_MNEMONIC_CMP &&
            b.imm.value.u && source.size!=32)) return {};
        if (site->second.show_target) {
            // Keep overload disambiguation beside the invocation, using
            // the same address comment as the full decompile view.
            const auto where="+0x"+hex_rva(*op.direct);
            if (!value.starts_with(where+" -> ")) return {};
            value.erase(0,where.size()+4);
            value+=" /* "+where+" */";
        }
        if (!swap && !dead_from(image,code,use.rva+read.ins.length,source.reg.value)) {
            // Preserve the full result if a later instruction can use it.
            // An EAX assignment here would invent high-half zeroing.
            if (!copy || source.size!=64) return {};
            value="rax="+value;
        }
    } else {
        value+="."+reg(source.reg.value)+evidence;
        // Keep a DLL separator inside the operand when the predicate
        // prefixes a logical negation. The address stays beside the call.
        if (!copy && value.find('!')<open) {
            value.insert(0,1,'(');
            value+=')';
        }
    }
    // Keep the physical call when its tested nonzero result is read again.
    // Normal rendering retains the call's existing input evidence and RVA.
    if (!copy && !expression && (!bound || inferred) && !call.compact_label &&
        !op.incoming && !op.non_branch_entry && !op.remote_label && !op.loop_head && !read.loop_head &&
        read.ins.mnemonic==ZYDIS_MNEMONIC_TEST && source.reg.value==ZYDIS_REGISTER_EAX &&
        eax_nonzero_reaches_copy_or_return(image,code,use.rva+read.ins.length)) return {};
    if (projected_at && op.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
        op.ins.opcode_map==ZYDIS_OPCODE_MAP_DEFAULT && op.ins.opcode==0xe8)
        *projected_at=std::prev(it)->first;
    if (copy) value=setup+reg(destination.reg.value)+"="+value;
    else if (kind!=Projection::Operand)
        value=render_condition(image,code,use,true,{source.reg.value,std::move(value)},expression);
    if (!expression && !replay && !annotated && value.size()>80) return {};
    return value;
}

// Work on the final compact order. Keep the original rows available for
// decompile, and reuse the first setup address and repeated-target decision.
// Keep the intermediate register when it can still be read. The second
// destination must be independent of the write, even through its address.
// This only changes the compact display; each load still executes once.
bool chained_move(const BodyRow &first,const BodyRow &second) {
    using Kind=BodyRowKind;
    if (first.kind!=Kind::Statement || second.kind!=Kind::Statement ||
        first.compact_count!=1 || second.compact_count!=1 || first.count!=1 || second.count!=1 ||
        first.indented!=second.indented || first.compact_exit() || second.compact_exit() ||
        first.region!=RegionForm::None || second.region!=RegionForm::None || second.compact_label) return false;
    const auto &a=*first.op,&b=*second.op;
    const auto m=a.ins.mnemonic;
    if ((m!=ZYDIS_MNEMONIC_MOV && !extending_move(m) && m!=ZYDIS_MNEMONIC_LEA) ||
        b.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || b.incoming || b.loop_head || b.guard_end ||
        std::uint64_t(first.rva)+a.ins.length!=second.rva ||
        (b.names && !b.names->inputs[1].empty()) || b.object_inputs[1]) return false;
    const auto &tmp=a.ops[0],&dst=b.ops[0],&src=b.ops[1];
    if (tmp.type!=ZYDIS_OPERAND_TYPE_REGISTER || tmp.size<32 || tmp.size!=dst.size ||
        src.type!=ZYDIS_OPERAND_TYPE_REGISTER || src.reg.value!=tmp.reg.value ||
        (m==ZYDIS_MNEMONIC_MOV && a.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
         a.ops[1].reg.value==tmp.reg.value)) return false;
    const auto full=full_register(tmp.reg.value);
    if (full==ZYDIS_REGISTER_RSP || uses_address(a.ops[1],full)) return false;
    if (dst.type==ZYDIS_OPERAND_TYPE_MEMORY) return !uses_address(dst,full);
    return dst.type==ZYDIS_OPERAND_TYPE_REGISTER && dst.reg.value!=tmp.reg.value &&
           full_register(dst.reg.value)!=ZYDIS_REGISTER_RSP;
}

bool chained_call_input(const FunctionCode &code,const BodyRow &prior,const BodyRow &call,bool selected=false) {
    if (prior.kind!=BodyRowKind::Statement || prior.op->ins.operand_count_visible!=2 ||
        code.transfers.contains(prior.rva) || code.transfers.contains(call.rva) ||
        (selected && prior.op->ops[1].type!=ZYDIS_OPERAND_TYPE_MEMORY)) return false;
    const auto *copy=call_input_copy(code,*prior.op,call,selected);
    return copy && chained_move(prior,{.rva=call.rva,.kind=BodyRowKind::Statement,
                                       .indented=call.indented,.op=copy,.text={}});
}

// A break at the top of a loop is the inverse of its entry test. If it
// follows a private load or call, keep that operation in the test itself.
// A continue still evaluates the operation before making the decision.
std::optional<BodyRow> loop_test(const Image &image,const FunctionCode &code,FunctionBody &body,
                                 const BodyRow &head,std::size_t &pos,std::size_t size) {
    using Form=RegionForm;
    const auto id=[&](std::size_t i){return body.compact_rows.empty() ? i : body.compact_rows[i];};
    const auto at=[&](std::size_t i)->const BodyRow& { return body.compact_at(id(i)); };
    auto part=[&](const BodyRow &test,const BodyRow *input)->std::string {
        if (!test.conditional() || test.compact_label || test.compact_exit() ||
            test.indented!=head.indented+1 || test.op->inline_guard) return {};
        if (input && (input->compact_label || !input->op || input->indented!=test.indented)) return {};
        bool taken;
        if (test.has_action()) {
            const auto &action=body.compact_at(test.inline_action-1);
            if (action.kind!=BodyRowKind::Text || action.text!="break" ||
                (test.region!=Form::If && test.region!=Form::Taken)) return {};
            taken=test.region==Form::If;
        } else {
            if (test.region!=Form::BreakIf && test.region!=Form::BreakUnless) return {};
            taken=test.region==Form::BreakUnless;
        }
        auto gate=test;
        gate.inline_action=0;
        return branch_expression(image,code,gate,taken,input);
    };
    std::string expr;
    BodyRow result{.rva=head.rva,.kind=BodyRowKind::Text,.saved_input=head.saved_input,
                   .indented=head.indented,.op=nullptr,.text={}};
    const auto start=pos;
    for (unsigned n=0;n<4 && pos+1<size;++n) {
        const auto *input=at(pos+1).conditional() ? nullptr : &at(pos+1);
        const auto next=pos+(input ? 2 : 1);
        if (next>=size) break;
        const auto &test=at(next);
        auto term=part(test,input);
        if (term.empty()) break;
        if (!n && head.conditional()) {
            expr=render_condition(image,code,head,true,{},true);
            if (expr.find(" || ")!=expr.npos) expr="("+expr+")";
        }
        if (!expr.empty() && term.find(" || ")!=term.npos) term="("+term+")";
        if (expr.size()+term.size()+4>104) break;
        if (!expr.empty()) {
            if (n==1 && !head.conditional() && expr.find(" || ")!=expr.npos) expr="("+expr+")";
            expr+=" && ";
        }
        expr+=term;
        result.saved_input|=test.saved_input || (input && input->saved_input);
        body.project_call(result,test.predicate_call(code,input),id(pos+1),id(next));
        pos=next;
    }
    if (pos==start) return {};
    if (body.track_sources)
        for (auto i=start;i<=pos;++i) body.include_source(result,id(i));
    result.text="while ("+expr+") {";
    return result;
}

// Keep a counted loop's last step with its post-test. Do not move the
// update across another read or a second entry to the comparison.
std::optional<BodyRow> advance_test(const Image &image,const FunctionCode &code,const BodyRow &step,
                                    const BodyRow &gate) {
    if (gate.kind!=BodyRowKind::Condition ||
        (gate.region!=RegionForm::Latch && gate.region!=RegionForm::LatchUnless &&
         !(gate.region==RegionForm::None && gate.op->loop_latch)) ||
        step.indented!=gate.indented+1 || step.compact_count!=1 || step.count!=1 ||
        step.compact_label || step.compact_exit() || step.region!=RegionForm::None ||
        gate.compact_label || gate.has_action() || gate.compact_exit() || gate.op->inline_guard ||
        gate.op->pair!=FunctionOp::Single || gate.op->comparisons!=1 || gate.op->compare_back) return {};
    const auto &op=*step.op;
    if (op.incoming || op.names || op.object_inputs[0] || (op.ins.attributes&special_prefix) ||
        step.rva+op.ins.length!=gate.rva || !op.ins.operand_count_visible ||
        op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.ops[0].size<32) return {};
    const auto dst=op.ops[0].reg.value;
    const auto full=full_register(dst);
    if (full==ZYDIS_REGISTER_RSP) return {};
    const auto m=op.ins.mnemonic;
    bool up=m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_INC;
    std::uint64_t by=1;
    if (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) {
        if (op.ins.operand_count_visible!=2 || op.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return {};
        by=op.ops[1].imm.value.u;
        if (op.ops[1].imm.is_signed && op.ops[1].imm.value.s<0) { up=!up; by=0-by; }
        if (!by || by>4096) return {};
    } else if (m!=ZYDIS_MNEMONIC_INC && m!=ZYDIS_MNEMONIC_DEC) return {};
    const auto cmp=code.ops.find(gate.rva);
    if (cmp==code.ops.end() || cmp==code.ops.begin() || &std::prev(cmp)->second!=step.op ||
        std::next(cmp)==code.ops.end() || &std::next(cmp)->second!=gate.op) return {};
    const auto &read=cmp->second;
    if (read.incoming || read.names || read.ins.mnemonic!=ZYDIS_MNEMONIC_CMP ||
        read.ins.operand_count_visible!=2) return {};
    unsigned uses=0;
    for (unsigned i=0;i<2;++i) {
        const auto &v=read.ops[i];
        if (v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) continue;
        if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || read.object_inputs[i]) return {};
        if (v.reg.value==dst) ++uses;
        else if (full_register(v.reg.value)==full) return {};
    }
    if (uses!=1) return {};
    auto change=by==1 ? (up ? "++" : "--")+reg(dst) :
                        "("+reg(dst)+(up ? "+=" : "-=")+integer(by)+")";
    auto test=render_condition(image,code,gate,true,{dst,change},true);
    auto at=test.find(change);
    if (at==test.npos || test.find(change,at+change.size())!=test.npos || test.size()>80) return {};
    return BodyRow{.rva=step.rva,.kind=BodyRowKind::Text,.saved_input=bool(step.saved_input || gate.saved_input),
                   .indented=gate.indented,.op=nullptr,.text="} while ("+test+")"};
}

// A register update may still be raw because a later call can consume
// its flags. Use the same bounded helper proof as a branch, including
// explicit observers of undefined flags, before displaying just its value.
bool compact_update(const Image &image,const FunctionCode &code,const BodyRow &row,
                    const BodyRow *previous,CallFlags &proof,BodyRow &result) {
    const auto &op=*row.op;
    const bool product=op.ins.mnemonic==ZYDIS_MNEMONIC_IMUL && op.ins.operand_count_visible>=2;
    if (!proof.remaining || row.compact_count!=1 || row.count!=1 || row.compact_exit() ||
        !op.ins.cpu_flags || (!product && !result_sets_zero_sign(op.ins,op.ops)) || !can_lift(op,true) ||
        full_register(op.ops[0].reg.value)==ZYDIS_REGISTER_RSP) return false;
    const auto bits=written_flags(*op.ins.cpu_flags);
    if (!(bits&op.live_flags_after)) return false;
    const auto it=code.ops.find(row.rva);
    if (it==code.ops.end() || &it->second!=row.op || !flags_unused_after(code,it,bits,proof)) return false;
    result=row;
    result.kind=BodyRowKind::Statement;
    result.text.clear();
    if (previous && !op.incoming && !op.loop_head && !op.non_branch_entry && !row.compact_label &&
        previous->indented==row.indented && !previous->compact_exit() && previous->compact_count==1 &&
        it!=code.ops.begin() && &std::prev(it)->second==previous->op && consumes_update(image,*previous,it)) {
        result.kind=BodyRowKind::Update;
        result.rva=previous->rva;
        result.count=previous->count+1;
        result.compact_label=previous->compact_label;
        result.saved_input|=previous->saved_input;
    }
    return true;
}

// Count adjacent instructions represented by one vector expression.
// Only legacy encodings are admitted. VEX/EVEX can affect other lanes.
unsigned vector_terms(const FunctionOp &op,const FunctionOp *prior) {
    const auto &ins=op.ins;
    const auto m=ins.mnemonic;
    const auto &dst=op.ops[0],&src=op.ops[1];
    if (m==ZYDIS_MNEMONIC_CMPSS || m==ZYDIS_MNEMONIC_CMPSD) {
        return ins.operand_count_visible==3 && xmm_operand(dst) && op.ops[2].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
            op.ops[2].imm.value.u<8 && (xmm_operand(src) || (src.type==ZYDIS_OPERAND_TYPE_MEMORY &&
            src.size==(m==ZYDIS_MNEMONIC_CMPSS ? 32 : 64)));
    }
    if (m==ZYDIS_MNEMONIC_MOVLPS || m==ZYDIS_MNEMONIC_MOVLPD) {
        const auto &mem=xmm_operand(dst) ? src : dst;
        return ins.operand_count_visible==2 && (xmm_operand(dst) || xmm_operand(src)) &&
               mem.type==ZYDIS_OPERAND_TYPE_MEMORY && mem.size==64;
    }
    const bool shuffle=m==ZYDIS_MNEMONIC_SHUFPS;
    if (!xmm_operand(dst) || (shuffle ? ins.operand_count_visible!=3 ||
        op.ops[2].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE : ins.operand_count_visible!=2)) return 0;
    const bool scalar=scalar_update(m)!=nullptr;
    if (scalar && prior && xmm_operand(src) &&
        prior->ins.mnemonic==(src.element_size==32 ? ZYDIS_MNEMONIC_MOVSS : ZYDIS_MNEMONIC_MOVSD) &&
        scalar_transfer(*prior)) {
        // A load clears the remaining lanes. Never duplicate that read
        // when the operation refers to the loaded value twice.
        return (xmm_operand(prior->ops[1]) || (dst.reg.value!=src.reg.value && !prior->names)) ? 2 : 0;
    }
    const auto before=prior && xmm_operand(prior->ops[1]) ? prior->ins.mnemonic : ZYDIS_MNEMONIC_INVALID;
    const bool integer=m==ZYDIS_MNEMONIC_CVTSI2SS || m==ZYDIS_MNEMONIC_CVTSI2SD;
    if (integer || m==ZYDIS_MNEMONIC_CVTSS2SD || m==ZYDIS_MNEMONIC_CVTSD2SS) {
        if (vector_logic(before)!='^' || prior->ops[1].reg.value!=dst.reg.value ||
            src.type!=ZYDIS_OPERAND_TYPE_REGISTER || src.reg.value==dst.reg.value ||
            (integer ? !integer_operand(src) : !xmm_operand(src)) || op.names || op.object_inputs[1]) return 0;
        return 2;
    }
    if (!xmm_operand(src)) return 0;
    if (shuffle || interleaves_dwords(m) || scalar || packed_update(m)) {
        if (whole_vector_move(before)) return 2;
        return shuffle || packed_update(m);
    }
    if (m==ZYDIS_MNEMONIC_MOVQ)
        return dst.reg.value==src.reg.value && (interleaves_dwords(before) || before==ZYDIS_MNEMONIC_SHUFPS) ? 2 : 0;
    if ((m==ZYDIS_MNEMONIC_MOVLHPS && interleaves_dwords(before)) ||
        (vector_logic(m)=='|' && vector_logic(before)=='~' && dst.reg.value!=src.reg.value)) return 2;
    return vector_logic(m) || m==ZYDIS_MNEMONIC_MOVHLPS || m==ZYDIS_MNEMONIC_MOVLHPS || m==ZYDIS_MNEMONIC_UNPCKLPD;
}

bool compact_vector(const BodyRow &row,const BodyRow *prior,BodyRow &result) {
    const auto &op=*row.op;
    const auto &ins=op.ins;
    if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || (ins.attributes&special_prefix) ||
        row.compact_count!=1 || row.count!=1 || row.compact_exit() || ins.operand_count_visible<2) return false;
    const bool pair=prior && (prior->kind==BodyRowKind::Vector || prior->kind==BodyRowKind::Assembly ||
        prior->kind==BodyRowKind::Statement) &&
        !row.compact_label && !op.incoming && !op.non_branch_entry && !op.loop_head &&
        prior->compact_count==1 && prior->count==1 && !prior->compact_exit() &&
        prior->indented==row.indented && prior->rva+prior->op->ins.length==row.rva &&
        prior->op->ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
        !(prior->op->ins.attributes&special_prefix) && prior->op->ins.operand_count_visible>=2 &&
        xmm_operand(prior->op->ops[0]) && xmm_operand(op.ops[0]) &&
        prior->op->ops[0].reg.value==op.ops[0].reg.value;
    const auto count=vector_terms(op,pair ? prior->op : nullptr);
    if (!count) return false;
    result=row;
    result.kind=BodyRowKind::Vector;
    result.text.clear();
    if (count==2) {
        result.rva=prior->rva;
        result.count=2;
        result.compact_label=prior->compact_label;
        result.saved_input|=prior->saved_input;
    }
    return true;
}

// A confirmed switch already expresses the lookup. Hide its straight-line
// address computation only if every case discards the scratch registers
// and flags. Stop at the selector itself, even if a predecessor calculated
// it by arithmetic which could look like another address adjustment.
std::uint32_t switch_setup(const Image &image,const FunctionCode &code,std::uint32_t jump,
                           unsigned &budget) {
    const auto &table=code.switches.at(jump);
    if (table.possible() || !table.table_load || !table.distinct_targets || table.distinct_targets>budget)
        return jump;
    auto it=code.ops.find(jump);
    const auto &branch=it->second;
    if (branch.incoming || branch.non_branch_entry || branch.ins.operand_count_visible!=1 ||
        branch.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || (branch.ins.attributes&special_prefix)) return jump;
    auto bit=[](ZydisRegister r) -> unsigned {
        const auto f=full_register(r);
        return f>=ZYDIS_REGISTER_RAX && f<=ZYDIS_REGISTER_R15 ? 1u<<(f-ZYDIS_REGISTER_RAX) : 0;
    };
    unsigned needed=bit(branch.ops[0].reg.value),written=0;
    // Prove only the suffix we will actually remove. An earlier LEA
    // can still be needed in a case even when the table load is not.
    ZyanU32 checked_flags=0;
    auto discard=[&](ZydisRegister dst,ZyanU32 flags) {
        const auto reg=bit(dst);
        const bool fresh=!(written&reg);
        flags&=~checked_flags;
        if (!fresh && !flags) return true;
        if (table.distinct_targets>budget) return false;
        bool safe=true;
        table.each_transfer([&](auto ip,unsigned) {
            if (!safe || !budget) {safe=false;return;}
            --budget;
            if (flags) {
                const auto arm=code.ops.find(ip);
                if (arm==code.ops.end()) {safe=false;return;}
                const auto &op=arm->second;
                const auto f=flag_access(op.ins,op.ops);
                if ((f.read|(op.live_flags_after&~f.overwritten))&flags) {safe=false;return;}
            }
            if (fresh && !unused_in_case(image,code,ip,dst)) safe=false;
        });
        if (safe) {
            written|=reg;
            checked_flags|=flags;
        }
        return safe;
    };
    auto start=jump;
    for (unsigned n=0;n<32 && it!=code.ops.begin();++n) {
        const auto &[ip,op]=*--it;
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        if (ip<table.compare || ip+ins.length!=start || op.incoming || op.non_branch_entry ||
            op.names || (ins.attributes&special_prefix)) break;
        if ((m==ZYDIS_MNEMONIC_CDQE || m==ZYDIS_MNEMONIC_CWDE) && (needed&bit(ZYDIS_REGISTER_RAX))) {
            if (!discard(ZYDIS_REGISTER_RAX,0)) break;
            start=ip;
            continue;
        }
        if (ins.operand_count_visible!=2 ||
            (m!=ZYDIS_MNEMONIC_MOV && !extending_move(m) && m!=ZYDIS_MNEMONIC_LEA && m!=ZYDIS_MNEMONIC_ADD))
            break;
        const auto &dst=op.ops[0],&src=op.ops[1];
        if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || dst.size<32 || !(needed&bit(dst.reg.value)) ||
            full_register(dst.reg.value)==ZYDIS_REGISTER_RSP) break;
        const auto reg=bit(dst.reg.value);
        if (m!=ZYDIS_MNEMONIC_ADD) needed&=~reg;
        if (src.type==ZYDIS_OPERAND_TYPE_MEMORY) {
            if (m!=ZYDIS_MNEMONIC_LEA && ip!=table.table_load && ip!=table.remap_load) break;
            needed|=bit(src.mem.base)|bit(src.mem.index);
        } else if (src.type==ZYDIS_OPERAND_TYPE_REGISTER && bit(src.reg.value)) needed|=bit(src.reg.value);
        else break;
        if (!discard(dst.reg.value,ins.cpu_flags ? written_flags(*ins.cpu_flags) : 0)) break;
        start=ip;
    }
    return start<=table.table_load ? start : jump;
}

// A conventional frame-pointer prologue has a short, lossless spelling.
// SUB sets flags while ENTER does not, so the size alone is insufficient.
std::optional<unsigned> enter_size(const FunctionCode &code,std::uint32_t entry,const BodyRow &save,
                                   const BodyRow &set,const BodyRow &next) {
    if (save.rva!=entry || code.fragment || code.windowed || !code.partial.empty() ||
        !code.bound || code.inferred || save.kind!=BodyRowKind::Stack ||
        set.kind!=BodyRowKind::Statement || save.count!=1 || save.op->ins.mnemonic!=ZYDIS_MNEMONIC_PUSH ||
        save.op->ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || save.op->ops[0].reg.value!=ZYDIS_REGISTER_RBP ||
        set.op->ins.mnemonic!=ZYDIS_MNEMONIC_MOV || save.rva+save.op->ins.length!=set.rva ||
        set.rva+set.op->ins.length!=next.rva) return {};
    auto plain=[entry](const BodyRow &row) {
        const auto &op=*row.op;
        return row.count==1 && row.compact_count==1 && row.region==RegionForm::None &&
               !row.indented && !row.saved_input && !row.compact_exit() &&
               (row.rva==entry || (!row.compact_label && !op.incoming)) && !op.loop_head && !op.non_branch_entry && !op.guard_end && !op.names &&
               op.ins.operand_width==64 && !(op.ins.attributes&special_prefix);
    };
    const auto &a=*set.op;
    if (!plain(save) || !plain(set) || a.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        a.ops[0].reg.value!=ZYDIS_REGISTER_RBP || a.ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        a.ops[1].reg.value!=ZYDIS_REGISTER_RSP) return {};
    // More saves follow the frame pointer. Keep them and any later SUB
    // explicit. ENTER 0 only represents the PUSH RBP and MOV RBP,RSP.
    if (next.op && next.op->ins.mnemonic==ZYDIS_MNEMONIC_PUSH && !code.automatic_types) return 0;
    if (next.kind!=BodyRowKind::Statement || !plain(next)) return {};
    const auto &b=*next.op;
    if (b.ins.mnemonic!=ZYDIS_MNEMONIC_SUB || b.live_flags_after ||
        b.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || b.ops[0].reg.value!=ZYDIS_REGISTER_RSP ||
        b.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return {};
    const auto size=b.ops[1].imm.value.u;
    if (!size || size>UINT16_MAX || size%8) return {};
    return static_cast<unsigned>(size);
}

// Compilers interleave register copies and nonvolatile saves. Express
// the pushes as one ordered list only when moving each push earlier
// crosses no stack reference and no write to the register being saved.
// Keep the copies in order and at their own addresses.
void compact_saves(const Image &image,const FunctionCode &code,FunctionBody &body) {
    if (code.fragment || code.windowed || !code.bound || code.inferred || !code.partial.empty() ||
        code.automatic_types || body.stack_depth) return;
    CompactRows rows{body};
    const auto size=rows.size;
    auto row_at=[&](std::size_t i) -> const BodyRow & {return body.compact_at(rows.id_at(i));};
    const auto entry=body.split_entry ? body.split_entry : code.ops.begin()->first;
    auto it=code.ops.find(entry);
    std::uint64_t ip=entry;
    std::array<ZydisRegister,8> saves;
    std::size_t begin=size,last=0;
    unsigned count=0,used=0,written=0;
    for (std::size_t i=0;i<size;++i) {
        const auto &row=row_at(i);
        if (row.rva!=ip || row.indented || row.region!=RegionForm::None || row.compact_exit() ||
            row.saved_input || row.compact_count!=1 || (i && row.compact_label) ||
            it==code.ops.end() || it->first!=ip || row.op!=&it->second) break;
        const auto valid=[&] {
            if (it==code.ops.end() || it->first!=ip) return false;
            const auto &op=it->second;
            return !(op.ins.attributes&special_prefix) && !op.names && !op.folded &&
                   !code.transfers.contains(it->first) && !op.object_inputs[0] && !op.object_inputs[1] && !op.guard_end &&
                   (ip==entry || (!op.incoming && !op.loop_head && !op.non_branch_entry));
        };
        if (row.kind==BodyRowKind::Stack) {
            if (count+row.count>saves.size()) break;
            for (unsigned n=0;n<row.count;++n,++it) {
                if (!valid()) return;
                const auto &op=it->second;
                if (op.ins.mnemonic!=ZYDIS_MNEMONIC_PUSH || op.ins.operand_width!=64 ||
                    op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return;
                const auto r=op.ops[0].reg.value;
                if (!nonvolatile_gpr(r,image.sysv_abi())) return;
                const auto bit=1u<<gpr_number(r);
                if ((used|written)&bit) return;
                used|=bit;
                saves[count++]=r;
                ip+=op.ins.length;
            }
            if (begin==size) begin=i;
            last=i;
            continue;
        }
        if (!valid() || row.count!=1) break;
        const auto &op=it->second;
        if (i || op.ins.mnemonic!=ZYDIS_MNEMONIC_ENDBR64) {
            const auto m=op.ins.mnemonic;
            if (row.kind!=BodyRowKind::Statement ||
                (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVSX &&
                 m!=ZYDIS_MNEMONIC_MOVSXD && m!=ZYDIS_MNEMONIC_MOVZX && m!=ZYDIS_MNEMONIC_LEA) ||
                op.ins.operand_count_visible!=2 || op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) break;
            const auto dst=gpr_number(op.ops[0].reg.value);
            if (dst<0 || dst==4) break;
            if (m==ZYDIS_MNEMONIC_LEA && op.ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY) {
                const auto &mem=op.ops[1].mem;
                if (gpr_number(mem.base)==4 || gpr_number(mem.index)==4) break;
            } else if (op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const auto src=gpr_number(op.ops[1].reg.value);
                if (src<0) break;
                if (src==4) {
                    // MOV RBP,RSP depends on the first push. Leave both
                    // visible and group only the saves after that pair.
                    if (m!=ZYDIS_MNEMONIC_MOV || count!=1 || saves[0]!=ZYDIS_REGISTER_RBP || op.ops[0].reg.value!=ZYDIS_REGISTER_RBP)
                        break;
                    count=0;
                    begin=size;
                }
            } else if (op.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) break;
            written|=1u<<dst;
        }
        ip+=op.ins.length;
        ++it;
    }
    if (last<=begin) return;
    const auto &first=row_at(begin);
    auto text=stack_list(std::span(saves).first(count),true,true);
    if (first.compact_label) text.insert(0,"L"+hex_rva(first.rva)+": ");
    BodyRow merged{.rva=first.rva,.kind=BodyRowKind::Text,.op=first.op,.text=std::move(text)};
    for (auto i=begin;i<=last;++i) if (row_at(i).kind==BodyRowKind::Stack) {
        body.include_source(merged,rows.id_at(i));
        if (i!=begin && i<default_native_limit) ++body.entry_savings;
    }
    rows.replace(begin,std::move(merged));
    auto &index=rows.ids;
    auto start=index.begin()+begin+1;
    auto end=index.begin()+last+1;
    index.erase(std::remove_if(start,end,[&](auto i){return body.compact_at(i).kind==BodyRowKind::Stack;}),end);
}

// A literal store can replace a distant temporary write without moving
// the memory access. Scan just a few adjacent display rows. Do not cross
// labels, implicit uses, memory-dependent definitions or grouped actions.
// Keep the original rows for the detailed view and paging.
void compact_store(const Image &image,const FunctionCode &code,CompactRows &rows,std::size_t &id,unsigned &budget) {
    auto &body=rows.body;
    auto &kept=rows.kept;
    const auto &row=body.compact_at(id);
    const auto &op=*row.op;
    const auto &src=op.ops[1];
    const auto simple=[&](const BodyRow &r) {
        return r.kind==BodyRowKind::Statement && r.count==1 && r.compact_count==1 &&
               !r.compact_label && !r.saved_input && !r.result_bits && !r.compact_exit() && r.region==RegionForm::None &&
               r.op && !r.op->names && !r.op->folded && r.op->ins.operand_count_visible==2 &&
               r.op->ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY && !(r.op->ins.attributes&special_prefix) &&
               !r.op->incoming && !r.op->non_branch_entry && !r.op->remote_label &&
               !code.transfers.contains(r.rva);
    };
    if (src.type!=ZYDIS_OPERAND_TYPE_REGISTER || !simple(row) || op.object_inputs[1] ||
        op.ops[0].size!=src.size || op.ins.address_width!=64) return;
    const auto reg=full_register(src.reg.value);
    if (reg<ZYDIS_REGISTER_RAX || reg>ZYDIS_REGISTER_R15 || reg==ZYDIS_REGISTER_RSP ||
        uses_address(op.ops[0],reg)) return;
    auto next=row.rva;
    for (auto k=kept;k && kept-k<12;) {
        --k;
        const auto &step=body.compact_at(rows.id_at(k));
        if (!simple(step) || step.indented!=row.indented || step.rva+step.op->ins.length!=next) return;
        const auto &ins=step.op->ins;
        const auto &d=step.op->ops[0],&s=step.op->ops[1];
        const auto m=ins.mnemonic;
        if (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_LEA && m!=ZYDIS_MNEMONIC_MOVSX &&
            m!=ZYDIS_MNEMONIC_MOVZX && m!=ZYDIS_MNEMONIC_MOVSXD &&
            m!=ZYDIS_MNEMONIC_XOR && m!=ZYDIS_MNEMONIC_SUB) return;
        if (d.type!=ZYDIS_OPERAND_TYPE_REGISTER || full_register(d.reg.value)!=reg) {
            if (uses_address(d,reg) || uses_address(s,reg) ||
                (s.type==ZYDIS_OPERAND_TYPE_REGISTER && full_register(s.reg.value)==reg)) return;
            next=step.rva;
            continue;
        }
        if (d.size<32 || (s.type==ZYDIS_OPERAND_TYPE_MEMORY && m!=ZYDIS_MNEMONIC_LEA) ||
            ((m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) && !choice_zero(*step.op))) return;
        --budget;
        const auto literal=register_literal(image,code,row.rva,src);
        if (!literal || !dead_from(image,code,row.rva+op.ins.length,reg)) return;
        auto address=value(image,row.rva,op,op.ops[0]);
        if (address.empty()) return;
        auto bytes=byte_literal(*literal,src.size);
        auto text=std::move(address)+"="+(bytes.empty() ? integer(*literal) : bytes);
        BodyRow merged{.rva=row.rva,.kind=BodyRowKind::Text,.indented=row.indented,.op=nullptr,.text=std::move(text)};
        body.include_source(merged,rows.id_at(k));
        body.include_source(merged,id);
        rows.materialize();
        for (auto j=k+1;j<kept;++j) rows.ids[j-1]=rows.ids[j];
        --kept;
        id=rows.add(std::move(merged));
        return;
    }
}

// Delay changes to row count until after structuring. A repeated
// destination can then shorten the labels without changing the CFG layout.
template<class RowAt>
std::uint16_t switch_group(const SwitchTable &table,std::size_t size,RowAt row) {
    const auto &targets=table.targets;
    if (table.possible() || targets.size()==table.distinct_targets) return 1;
    std::uint32_t seen[12];
    unsigned count=0;
    std::uint16_t pages=0;
    auto i=row(0).first_case;
    while (pages<switch_rows && pages<size && i<targets.size()) {
        const auto &r=row(pages);
        if (r.kind!=BodyRowKind::SwitchPage || r.rva!=row(0).rva || r.first_case!=i ||
            r.indented!=row(0).indented || (pages && r.compact_label)) break;
        const auto prior=count;
        bool shared=false;
        for (unsigned n=0;n<switch_runs && i<targets.size();++n) {
            const auto ip=targets[i++];
            while (i<targets.size() && targets[i]==ip) ++i;
            const auto match=std::find(seen,seen+count,ip);
            if (match<seen+prior) shared=true;
            if (match==seen+count) {
                if (count==std::size(seen)) return pages;
                seen[count++]=ip;
            }
        }
        if (pages && !shared) break;
        ++pages;
    }
    return pages ? pages : 1;
}

std::size_t line_cost(std::string_view text);

unsigned fold_lanes(const Image &image,const FunctionCode &code,FunctionBody &body,
                    std::size_t pos,std::size_t size,std::size_t &id) {
    const auto id_at=[&](std::size_t i) {return body.compact_rows.empty() ? i : body.compact_rows[i];};
    auto &first=body.compact_at(id);
    const auto candidate=[](const BodyRow &r) {
        return (r.kind==BodyRowKind::Vector || r.kind==BodyRowKind::Statement) && r.op &&
            r.op->ins.operand_count_visible>=2 && xmm_operand(r.op->ops[0]) &&
            (r.count==1 || (r.kind==BodyRowKind::Vector && r.count==2)) && r.compact_count==1 &&
            r.region==RegionForm::None && !r.compact_label && !r.compact_exit() && !r.result_bits &&
            !r.projected_calls && !r.late_preview;
    };
    if (pos+1>=size || !candidate(first) || !candidate(body.compact_at(id_at(pos+1)))) return 1;
    const auto kind=first.op->ins.mnemonic;
    bool arithmetic=scalar_update(kind) || kind==ZYDIS_MNEMONIC_MOVSS || kind==ZYDIS_MNEMONIC_MOVSD;
    bool permute=first.op->ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && !scalar_update(kind);
    if (!arithmetic && !permute) return 1;
    lane_fold::Scalar scalar;
    lane_fold::Permutation lanes;
    std::string best;
    std::size_t saved=0,cost=0;
    unsigned operations=0,used=1;
    std::uint64_t expected=first.rva;
    // Break long streams into independent expressions. Only complete rows
    // are eligible. A paired row may have its anchor on the first MOV and
    // its FunctionOp on the following instruction.
    for (unsigned n=0;n<12 && pos+n<size;++n) {
        auto &row=body.compact_at(id_at(pos+n));
        if (!candidate(row) || row.rva!=expected || row.indented!=first.indented) break;
        const auto feed=[&](const FunctionOp &op) {
            const auto &ins=op.ins;
            if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || ins.operand_count_visible<2 ||
                !xmm_operand(op.ops[0]) || (ins.attributes&(special_prefix|ZYDIS_ATTRIB_HAS_SEGMENT)) ||
                op.names || op.fixed_index || op.no_return || op.folded ||
                (operations && (op.incoming || op.non_branch_entry || op.loop_head || op.remote_label)) ||
                code.transfers.contains(static_cast<std::uint32_t>(expected))) return false;
            if (arithmetic) arithmetic=scalar.add(op,scalar_update(ins.mnemonic),[&](const auto &v,unsigned bits) {
                return scalar_value(image,static_cast<std::uint32_t>(expected),op,v,bits);
            });
            if (permute) permute=lanes.add(op);
            ++operations;
            expected+=ins.length;
            return arithmetic || permute;
        };
        if (row.count==2) {
            const auto src=code.ops.find(row.rva);
            if (src==code.ops.end() || !feed(src->second)) break;
            const auto next=std::next(src);
            if (next==code.ops.end() || next->first!=expected || &next->second!=row.op) break;
        }
        if (!feed(*row.op)) break;
        cost+=line_cost(render_row(image,code,body,row,true));
        if (!n || (operations<3 && !arithmetic)) continue;
        auto expr=arithmetic ? scalar.assignment() : lanes.assignment();
        if (expr.empty()) continue;
        const auto after=line_cost(expr);
        if (cost<=after+saved) continue;
        best=std::move(expr);
        saved=cost-after;
        used=n+1;
    }
    if (used==1) return 1;
    BodyRow merged{.rva=first.rva,.kind=BodyRowKind::Text,.indented=first.indented,.op=nullptr,.text=std::move(best)};
    for (unsigned i=0;i<used;++i) {
        const auto input=id_at(pos+i);
        merged.saved_input|=body.compact_at(input).saved_input;
        body.include_source(merged,input);
    }
    id=body.rows.size()+body.alternatives.size();
    body.alternatives.push_back(std::move(merged));
    return used;
}

// Do this after frame verification, call binding and structuring. A
// register save can be hidden while an adjacent spill must still print.
// Keep the original rows for decompile and the first MOV as the anchor.
// The continuation after an import may be outside a runtime record.
// This does not invalidate independent argument definitions before it.
// Bind only a complete provider-checked register signature, with no
// intervening reads, calls, alternate entries or register dependencies.
// Do not change the evidence available to callers of this function.
std::optional<unsigned> fold_import_setup(const Image &image,const FunctionCode &code,FunctionBody &body,
                                          std::size_t kept,std::size_t &id) {
    const auto &call=body.rows[id];
    if (!image.import_directory.present || image.sysv_abi() ||
        code.fragment || code.windowed || code.inferred || code.automatic_types ||
        call.op->direct || call.op->no_return || call.op->ops[0].type!=ZYDIS_OPERAND_TYPE_MEMORY ||
        call.op->ops[0].mem.base!=ZYDIS_REGISTER_RIP) return {};
    const auto plain=[&](const BodyRow &row) {
        return row.op && !row.compact_label && !row.compact_exit() &&
            row.region==RegionForm::None && row.indented==call.indented && !row.saved_input &&
            !row.late_preview && !row.preview_input && row.compact_count==1 && !row.projected_calls;
    };
    const auto usable=[&](std::uint32_t rva,const FunctionOp &op) {
        return !op.incoming && !op.non_branch_entry && !op.guard_end && !op.loop_head && !op.folded &&
            !op.names && !op.object_inputs[0] && !op.object_inputs[1] && op.ins.address_width==64 &&
            !(op.ins.attributes&special_prefix) && !code.transfers.contains(rva);
    };
    if (!plain(call)) return {};
    // CallSetup starts at the first physical write. Preserve the row as
    // one source and decline chains with hidden copies or incoming values.
    const bool grouped=call.kind==BodyRowKind::CallSetup;
    auto first=code.ops.find(call.rva);
    if (first==code.ops.end()) return {};
    auto site=first;
    if (grouped) {
        if (!call.count || call.count>4 || call.entry_inputs) return {};
        for (unsigned i=0;i<call.count;++i) if (++site==code.ops.end()) return {};
    } else if (call.kind!=BodyRowKind::Statement || call.count!=1) return {};
    const auto ip=site->first;
    if (&site->second!=call.op || !usable(ip,*call.op) || code.known_calls.contains(ip)) return {};
    const auto linkage=ordinary_import_target_name(image,ip,call.op->ins,call.op->ops[0]);
    if (linkage.empty()) return {};
    const auto signature=win64_import_bank(linkage);
    if (!signature.count || (grouped ? signature.count!=call.count : signature.count>kept))
        return {};
    constexpr ZydisRegister bank[]={ZYDIS_REGISTER_RCX,ZYDIS_REGISTER_RDX,ZYDIS_REGISTER_R8,ZYDIS_REGISTER_R9};
    const auto input_id=[&](std::size_t i) {
        const auto at=kept-signature.count+i;
        return body.compact_rows.empty() ? at : body.compact_rows[at];
    };
    struct Input { std::uint32_t rva; const FunctionOp *op; };
    std::array<Input,4> inputs{};
    std::uint32_t start=0,next=0;
    unsigned written=0;
    for (unsigned i=0;i<signature.count;++i) {
        Input row{};
        if (grouped) {
            row={first->first,&first->second};
            ++first;
        } else {
            if (input_id(i)>=body.rows.size()) return {};
            const auto &input=body.rows[input_id(i)];
            if (!plain(input) || input.kind!=BodyRowKind::Statement || input.count!=1) return {};
            row={input.rva,input.op};
        }
        if (!i) start=row.rva;
        else if (row.rva!=next) return {};
        const auto &op=*row.op;
        if (!usable(row.rva,op)) return {};
        const auto &dst=op.ops[0],&src=op.ops[1];
        if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || (dst.size!=32 && dst.size!=64)) return {};
        const auto parent=full_register(dst.reg.value);
        unsigned pos=0;
        while (pos<signature.count && bank[pos]!=parent) ++pos;
        if (pos==signature.count || inputs[pos].op || dst.size!=signature.bits[pos]) return {};
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV) {
            if (src.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const auto j=gpr_number(src.reg.value);
                if (j<0 || j>=16 || src.size!=dst.size || (written&(1u<<j))) return {};
            } else if (src.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return {};
        } else if (op.ins.mnemonic!=ZYDIS_MNEMONIC_LEA || dst.size!=64 ||
                   src.type!=ZYDIS_OPERAND_TYPE_MEMORY || src.mem.base!=ZYDIS_REGISTER_RIP) return {};
        if (!image.loader_unchanged(row.rva,op.ins.length)) return {};
        inputs[pos]=row;
        written|=1u<<ZydisRegisterGetId(parent);
        next=row.rva+op.ins.length;
    }
    if (next!=ip) return {};
    auto text=statement(image,ip,*call.op,true,call.repeated_call);
    if (!text.starts_with("call iat[")) return {};
    text.erase(0,5);
    text+='(';
    for (unsigned i=0;i<signature.count;++i) {
        const auto &row=inputs[i];
        const auto &op=*row.op;
        auto arg=op.ins.mnemonic==ZYDIS_MNEMONIC_LEA ?
            location(image,row.rva,op,op.ops[1],false) : value(image,row.rva,op,op.ops[1]);
        if (arg.empty()) return {};
        if (i) text+=',';
        text+=arg;
    }
    text+=')';
    BodyRow merged{.rva=start,.kind=BodyRowKind::Text,
                   .indented=call.indented,.op=call.op,.text=std::move(text)};
    if (!grouped) for (unsigned i=0;i<signature.count;++i) body.include_source(merged,input_id(i));
    body.include_source(merged,id);
    id=body.rows.size()+body.alternatives.size();
    body.alternatives.push_back(std::move(merged));
    return grouped ? 0u : signature.count;
}

void group_moves(const Image &image,const FunctionCode &code,FunctionBody &body) {
    if (image.project || code.overlap) return;
    compact_saves(image,code,body);
    unsigned stores=code.fragment || code.windowed || !code.partial.empty() ? 0 : 32;
    CompactRows rows{body};
    const auto size=rows.size;
    auto &kept=rows.kept;
    auto id_at=[&](std::size_t i){return rows.id_at(i);};
    auto plain=[&](const BodyRow &r) {
        return r.kind==BodyRowKind::Statement && r.count==1 && r.compact_count==1 &&
               !r.compact_exit() && r.region==RegionForm::None && r.op->ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
               !r.op->names && !r.op->object_inputs[0] && !r.op->object_inputs[1] &&
               !r.op->folded && r.op->ins.operand_count_visible==2 && r.op->ins.address_width==64 &&
               !(r.op->ins.attributes&special_prefix) && !code.transfers.contains(r.rva);
    };
    unsigned copies=0;
    // In a threaded interpreter the same mapping can occur at dozens of
    // jumps. Keep the first full listing. Later jumps retain their own
    // selector and address, and remain independently addressable by slot.
    using TableKey=std::tuple<std::uint32_t,std::uint32_t,bool,bool>;
    std::map<TableKey,std::uint32_t> listed;
    rows.run([&](std::size_t i,std::size_t id,const BodyRow &first)->unsigned {
        unsigned n=1;
        if (first.kind==BodyRowKind::SwitchPage) {
            auto &row=body.compact_at(id);
            const auto &table=code.switches.at(first.rva);
            auto at=[&](unsigned j)->const BodyRow & {return body.compact_at(id_at(i+j));};
            if (!first.first_case && table.pointer_slots && !table.otherwise &&
                (table.distinct_targets>=3 || !table.case_pages.empty()) &&
                table.case_pages.size()<size-i && code.switches.size()>1) {
                const auto key=TableKey{table.pointer_base,table.pointer_slots,table.prefix,table.possible()};
                const auto [prior,inserted]=listed.try_emplace(key,first.rva);
                if (!inserted && prior->second!=first.rva &&
                    code.switches.at(prior->second).targets==table.targets) {
                    unsigned pages=1;
                    for (auto offset:table.case_pages) {
                        const auto &next=at(pages);
                        if (next.kind!=BodyRowKind::SwitchPage || next.rva!=first.rva || next.first_case!=offset ||
                            next.indented!=first.indented || next.compact_label) break;
                        ++pages;
                    }
                    if (pages==table.case_pages.size()+1) {
                        // A register jump can overwrite its own index with
                        // the destination pointer. Refer to the value at the
                        // read, not the value of that register at the JMP.
                        const auto selector=table.prefix ? first.rva : table.compare;
                        auto text=std::string(table.prefix ? "known slots " : table.possible() ? "possible table " : "switch ")+
                            table.selector+" at +0x"+hex_rva(selector)+" = +0x"+hex_rva(prior->second)+"[*]";
                        if (first.compact_label) text.insert(0,"L"+hex_rva(first.rva)+": ");
                        rows.emit({.rva=first.rva,.kind=BodyRowKind::Text,
                            .compact_label=first.compact_label,.indented=first.indented,.op=nullptr,.text=std::move(text)});
                        return pages;
                    }
                }
            }
            row.compact_count=switch_group(table,size-i,at);
            n=row.compact_count;
            if (n>1) row.text.clear();
        } else if (!i && size>=3 && first.kind==BodyRowKind::Stack) {
            const auto entry=body.split_entry ? body.split_entry : code.ops.begin()->first;
            if (const auto bytes=enter_size(code,entry,first,body.compact_at(id_at(1)),body.compact_at(id_at(2)))) {
                auto text="enter "+(image.legacy_text ? std::to_string(*bytes) : display::hex_offset(*bytes,false));
                if (first.compact_label) text.insert(0,"L"+hex_rva(first.rva)+": ");
                BodyRow merged{.rva=first.rva,.kind=BodyRowKind::Text,.op=nullptr,.text=std::move(text)};
                n=*bytes ? 3 : 2;
                rows.sources(merged,i,n);
                id=rows.add(std::move(merged));
                if (!*bytes) ++body.entry_savings;
            }
        } else if (i+1<size && plain(first)) {
            const unsigned m=first.op->ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY ? 0 : 1;
            const auto &mem=first.op->ops[m];
            const auto base=mem.type==ZYDIS_OPERAND_TYPE_MEMORY ? mem.mem.base : ZYDIS_REGISTER_NONE;
            if (mem.type==ZYDIS_OPERAND_TYPE_REGISTER && first.op->ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER) ++copies;
            if (base>=ZYDIS_REGISTER_RAX && base<=ZYDIS_REGISTER_R15 && (mem.size==32 || mem.size==64)) {
                const auto [count,saved]=ir::memory_moves(*first.op,[&](unsigned j)->const BodyRow * {
                    if (i+j>=size) return nullptr;
                    const auto &next=body.compact_at(id_at(i+j));
                    if (j && (!plain(next) || !follows(body.compact_at(id_at(i+j-1)),next) ||
                        next.compact_label || next.op->guard_end || next.op->loop_head || next.op->non_branch_entry))
                        return nullptr;
                    return &next;
                });
                n=count;
                // For a pair, retaining both address expressions makes
                // the offset and its own evidence row directly searchable.
                if (n<3) n=1;
                else {
                    id=rows.add({.rva=first.rva,.kind=BodyRowKind::MoveList,
                        .count=static_cast<std::uint8_t>(n),.compact_label=first.compact_label,
                        .saved_input=saved,.indented=first.indented,.op=first.op,.text={}});
                    rows.sources(body.alternatives.back(),i,n,true);
                }
            }
        }
        // Preserve any existing move list. A literal substitution must
        // never split a run of adjacent stores into separate lines.
        if (n==1 && !code.windowed && !code.fragment && first.op &&
            (first.kind==BodyRowKind::Vector || first.kind==BodyRowKind::Statement) &&
            first.op->ins.operand_count_visible>=2 && xmm_operand(first.op->ops[0]))
            n=fold_lanes(image,code,body,i,size,id);
        if (n==1 && stores && kept && first.kind==BodyRowKind::Statement &&
            first.op && first.op->ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
            first.op->ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY)
            compact_store(image,code,rows,id,stores);
        if (n==1 && id<body.rows.size() && body.rows[id].op &&
            body.rows[id].op->ins.mnemonic==ZYDIS_MNEMONIC_CALL) {
            if (const auto count=fold_import_setup(image,code,body,kept,id)) kept-=*count;
        }
        rows.keep(id);
        return n;
    });
    // Literal stores can look back across independent copies. Leave
    // those rows intact until every store has inspected its inputs.
    if (copies<3 || !code.local_branches_known() || code.windowed || code.fragment) return;
    CompactRows pass{body};
    pass.run([&](std::size_t i,std::size_t id,const BodyRow &first)->unsigned {
        unsigned n=1;
        if (i+2<kept && plain(first) && first.op->ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER) {
            n=ir::register_moves([&](unsigned j)->const BodyRow * {
                if (i+j>=kept) return nullptr;
                const auto &next=body.compact_at(id_at(i+j));
                if (j && (!plain(next) || !follows(body.compact_at(id_at(i+j-1)),next) ||
                    next.compact_label || next.op->guard_end || next.op->loop_head || next.op->non_branch_entry))
                    return nullptr;
                return &next;
            });
            if (n<3) n=1;
            else {
                id=pass.add({.rva=first.rva,.kind=BodyRowKind::MoveList,
                    .count=static_cast<std::uint8_t>(n),.compact_label=first.compact_label,
                    .indented=first.indented,.op=first.op,.text={}});
                pass.sources(body.alternatives.back(),i,n,true);
            }
        }
        pass.keep(id);
        return n;
    });
}

// Remove a whole literal setup only when the rendered load overwrites
// its own index. Follow the actual instruction sequence as well as the
// displayed rows. A folded pointer load may include a separate base reload.
void trim_index_setup(const FunctionCode &code,CompactRows &rows,const BodyRow &load) {
    auto &kept=rows.kept;
    const auto &op=*load.op;
    const auto &dst=op.ops[0],&src=op.ops[1];
    if (load.compact_label || load.compact_count!=1 || load.count!=1 ||
        (load.kind!=BodyRowKind::Statement && load.kind!=BodyRowKind::ReturnValue &&
         load.kind!=BodyRowKind::PointerLoad) ||
        (op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV && op.ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX &&
         op.ins.mnemonic!=ZYDIS_MNEMONIC_MOVSX && op.ins.mnemonic!=ZYDIS_MNEMONIC_MOVSXD) ||
        dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || dst.size<32 || src.type!=ZYDIS_OPERAND_TYPE_MEMORY ||
        full_register(dst.reg.value)!=src.mem.index) return;
    const auto reg=src.mem.index;
    auto it=code.ops.find(load.rva);
    if (it==code.ops.end()) return;
    auto base_reload=[&](const FunctionOp &base) {
        const auto &d=base.ops[0],&s=base.ops[1];
        return base.ins.mnemonic==ZYDIS_MNEMONIC_MOV && d.type==ZYDIS_OPERAND_TYPE_REGISTER &&
               d.reg.value==src.mem.base && s.type==ZYDIS_OPERAND_TYPE_MEMORY && !uses_address(s,reg);
    };
    const bool pointer=load.kind==BodyRowKind::PointerLoad;
    if (pointer) {
        if (!base_reload(it->second) || std::next(it)==code.ops.end() || &std::next(it)->second!=&op) return;
    } else if (&it->second!=&op) return;
    bool reload=false;
    for (auto k=kept;k && kept-k<16;) {
        --k;
        const auto &row=rows.body.compact_at(rows.id_at(k));
        if ((row.kind!=BodyRowKind::Statement && row.kind!=BodyRowKind::Update) ||
            row.compact_count!=1 || row.compact_exit() || row.compact_label || row.saved_input ||
            row.region!=RegionForm::None || row.indented!=load.indented || !row.count) return;
        bool seed=false;
        for (unsigned n=row.count;n;--n) {
            if (it==code.ops.begin() || it->second.incoming || it->second.non_branch_entry) return;
            const auto next=it->first;
            const auto &[ip,step]=*--it;
            const auto &ins=step.ins;
            if (ip+ins.length!=next || (n==row.count && &step!=row.op) || step.names) return;
            if (!pointer && k+1==kept && row.count==1 && base_reload(step)) {
                reload=true;
                break;
            }
            const auto &d=step.ops[0],&s=step.ops[1];
            if (d.type!=ZYDIS_OPERAND_TYPE_REGISTER || full_register(d.reg.value)!=reg || d.size<32 ||
                (ins.cpu_flags && (step.live_flags_after&written_flags(*ins.cpu_flags))) ||
                (ins.operand_count_visible>1 && s.type==ZYDIS_OPERAND_TYPE_MEMORY)) return;
            seed=(ins.mnemonic==ZYDIS_MNEMONIC_MOV && s.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) ||
                 ((ins.mnemonic==ZYDIS_MNEMONIC_SUB || ins.mnemonic==ZYDIS_MNEMONIC_XOR) &&
                  s.type==ZYDIS_OPERAND_TYPE_REGISTER && d.reg.value==s.reg.value);
            if (seed && n!=1) return;
            if (!seed && (!compound_operator(ins.mnemonic) && !integer_shift(ins.mnemonic) &&
                ins.mnemonic!=ZYDIS_MNEMONIC_IMUL && ins.mnemonic!=ZYDIS_MNEMONIC_INC &&
                ins.mnemonic!=ZYDIS_MNEMONIC_DEC && ins.mnemonic!=ZYDIS_MNEMONIC_NEG &&
                ins.mnemonic!=ZYDIS_MNEMONIC_NOT)) return;
        }
        if (it->first!=row.rva) return;
        if (!seed) continue;
        if (reload) {
            rows.materialize();
            rows.ids[k]=rows.ids[kept-1];
        }
        kept=k+reload;
        return;
    }
}

// In large switch bodies many arms end in CALL followed by a direct
// jump to the same continuation. A rendering window may not include
// that continuation. Decode a small subgraph from the verified listing
// and reuse the normal all-path liveness check once per landing.
unsigned unused_win64_inputs(const Image &image,std::span<const FlowInstruction> listing,std::uint32_t first) {
    std::pmr::monotonic_buffer_resource storage;
    FunctionCode landing(&storage);
    landing.has_targets=true;
    std::array<std::uint32_t,8> work{first};
    unsigned pending=1;
    for (unsigned i=0;i<pending && landing.ops.size()<32;++i) {
        auto ip=work[i];
        auto it=std::lower_bound(listing.begin(),listing.end(),ip,[](const auto &op,auto at){return op.ip<at;});
        for (;it!=listing.end() && it->ip==ip && landing.ops.size()<32;++it) {
            if (it->flow==Flow::Call || it->flow==Flow::IndirectJump || it->no_return) break;
            const auto [pos,fresh]=landing.ops.try_emplace(ip);
            if (!fresh) break;
            auto &op=pos->second;
            if (!intel_decoder().read(image.at(ip,true),op.ins,op.ops) || op.ins.length!=it->length) return 0;
            if (it->flow==Flow::Conditional || it->flow==Flow::Jump) {
                if (!op.ins.raw.imm[0].is_relative ||
                    std::int64_t(ip)+it->length+op.ins.raw.imm[0].value.s!=it->target) return 0;
                op.direct=it->target;
                if (pending<work.size()) work[pending++]=it->target;
            }
            if (it->stops()) break;
            ip+=it->length;
        }
    }
    link_targets(landing);
    constexpr ZydisRegister inputs[]={ZYDIS_REGISTER_RCX,ZYDIS_REGISTER_RDX,ZYDIS_REGISTER_R8,ZYDIS_REGISTER_R9};
    unsigned unused=0;
    for (unsigned i=0;i<std::size(inputs);++i)
        if (dead_from(image,landing,first,inputs[i])) unused|=1u<<i;
    return unused;
}

void compact_first_uses(const Image &image,const FunctionCode &code,FunctionBody &body,CallFlags &proof,
                        std::span<const FlowInstruction> listing={}) {
    // A checked frame teardown can separate an unresolved exit from
    // a straight-line call. Keep the exit and all control rows intact.
    const bool local_setters=!code.windowed && !code.partial.empty() && body.call_exits.value_or(false);
    const bool dispatch_only=!local_setters && !code.local_branches_known();
    const bool calls_only=local_setters ||
        (code.windowed && (!code.transfers.empty() || !code.jumps.empty() || !code.switches.empty()));
    const bool window_inputs=code.windowed && !image.sysv_abi() && !listing.empty() &&
        code.partial.empty() && !code.known_calls.empty();
    if (image.project || code.fragment || code.overlap ||
        (dispatch_only && (code.partial!="interrupt transfer" || code.switches.empty() ||
                           code.breakpoints==FunctionCode::Breakpoints::Unknown)) ||
        (calls_only && !local_setters && !window_inputs)) return;
    CompactRows rows{body};
    const auto size=rows.size;
    auto &kept=rows.kept;
    auto id_at=[&](std::size_t i){return rows.id_at(i);};
    unsigned budget=calls_only ? 0 : 32,switch_budget=512;
    std::map<std::uint32_t,unsigned> landings;
    const auto unused_after_jump=[&](const BodyRow &call) -> unsigned {
        if (!window_inputs || !call.op || call.op->no_return) return 0;
        const auto it=code.ops.find(call.rva+call.op->ins.length);
        if (it==code.ops.end() || code.transfers.contains(it->first)) return 0;
        const auto &jump=it->second;
        if (jump.ins.mnemonic!=ZYDIS_MNEMONIC_JMP || !jump.ins.raw.imm[0].is_relative ||
            !jump.direct || !jump.linked()) return 0;
        if (const auto cached=landings.find(*jump.direct);cached!=landings.end()) return cached->second;
        if (landings.size()>=16) return 0;
        return landings.emplace(*jump.direct,unused_win64_inputs(image,listing,*jump.direct)).first->second;
    };
    const auto trim_switch=[&](const BodyRow &row) {
        const auto start=switch_setup(image,code,row.rva,switch_budget);
        auto prior=kept;
        while (prior && start<row.rva) {
            const auto &r=body.compact_at(id_at(--prior));
            if (r.rva<start || r.rva>=row.rva || r.compact_label || r.indented!=row.indented ||
                r.region!=RegionForm::None || r.compact_exit() || !r.op ||
                (r.kind!=BodyRowKind::Statement && r.kind!=BodyRowKind::Assembly &&
                 r.kind!=BodyRowKind::Update && r.kind!=BodyRowKind::Copy && r.kind!=BodyRowKind::PointerLoad))
                break;
            if (r.rva==start) {
                kept=prior;
                break;
            }
        }
    };
    rows.run([&](std::size_t i,std::size_t id,const BodyRow &first) {
        const auto start=i;
        if (calls_only && first.kind!=BodyRowKind::ForwardCall) {
            // Keep unrelated rows unchanged in a window with remote edges.
        } else if (first.kind==BodyRowKind::SwitchPage || dispatch_only) {
            // A local switch can discard scratch registers even when an
            // unrelated path stops at a trap. Keep other rows unchanged.
            if (first.kind==BodyRowKind::SwitchPage && !first.first_case && !first.compact_label && kept && switch_budget)
                trim_switch(first);
        } else if (i+1<size && !code.windowed && !first.compact_label &&
            ((first.kind==BodyRowKind::Text && first.text=="while (true) {") ||
             (first.conditional() && (first.region==RegionForm::While || first.region==RegionForm::WhileTaken)))) {
            if (auto header=loop_test(image,code,body,first,i,size)) {
                id=rows.add(std::move(*header));
            }
        } else if (i+1<size && !code.windowed && (first.kind==BodyRowKind::Assembly ||
                   (first.kind==BodyRowKind::Vector && first.op->ins.mnemonic==ZYDIS_MNEMONIC_MOVQ) ||
                   (first.kind==BodyRowKind::Statement && scalar_update(first.op->ins.mnemonic)))) {
            BodyRow update{};
            const auto *prior=kept ? &body.compact_at(id_at(kept-1)) : nullptr;
            if ((first.kind==BodyRowKind::Assembly && compact_update(image,code,first,prior,proof,update)) ||
                compact_vector(first,prior,update)) {
                if (update.count>1) --kept;
                id=rows.add(std::move(update));
            }
        } else if (i+1<size && first.kind==BodyRowKind::Statement && chained_move(first,body.compact_at(id_at(i+1)))) {
            const auto &second=body.compact_at(id_at(i+1));
            id=rows.add({.rva=first.rva,.kind=BodyRowKind::Statement,.compact_count=2,
                .compact_label=first.compact_label,.saved_input=bool(first.saved_input || second.saved_input),
                .late_preview=first.late_preview,.indented=first.indented,.op=first.op,.text={}});
            rows.sources(body.alternatives.back(),i,2,true);
            ++i;
        } else if (i+1<size && !code.windowed && first.kind==BodyRowKind::Statement &&
                   body.compact_at(id_at(i+1)).kind==BodyRowKind::Condition) {
            if (auto latch=advance_test(image,code,first,body.compact_at(id_at(i+1)))) {
                body.include_source(*latch,id);
                body.include_source(*latch,id_at(i+1));
                id=rows.add(std::move(*latch));
                ++i;
            }
        } else if (first.op && first.op->ins.mnemonic==ZYDIS_MNEMONIC_CALL) {
            // Fold only in final display order. Preserve both writes, even
            // when the callee can read the temporary as a private input.
            if (kept && first.kind==BodyRowKind::CallSetup && !first.compact_label && first.compact_count==1) {
                const auto &prior=body.compact_at(id_at(kept-1));
                if (chained_call_input(code,prior,first)) {
                    auto chain=first;
                    chain.rva=prior.rva;
                    if (prior.late_preview && !chain.late_preview) chain.late_preview=1;
                    chain.compact_label=prior.compact_label;
                    chain.saved_input|=prior.saved_input;
                    chain.compact_count=2;
                    ++chain.count;
                    chain.text.clear();
                    if (prior.source_rows || prior.projected_calls) {
                        body.include_source(chain,id_at(kept-1));
                        if (first.projected_calls && !first.source_rows) body.include_source(chain,id);
                    }
                    --kept;
                    id=rows.add(std::move(chain));
                }
            }
            const auto &call=body.compact_at(id);
            std::array<const BodyRow *,8> preceding{};
            const auto n=std::min(kept,body.has_immediate_push ? preceding.size() : std::size_t{6});
            CallArgumentValues prepared;
            // Allow four PUSH/POP pairs. The scan never crosses
            // an earlier call, so a newly recognized site cannot spend the
            // allowance of a later, independent argument group.
            if (n && call.kind==BodyRowKind::ForwardCall) {
                for (std::size_t j=0;j<n;++j) preceding[j]=&body.compact_at(id_at(kept-1-j));
                prepared=nearby_call_values(image,code,call,std::span(preceding).first(n),statement,
                                            unused_after_jump(call),local_setters);
            }
            std::string text;
            std::uint32_t projected_at=UINT32_MAX;
            if (i+1<size && budget) {
                --budget;
                text=projected_call(image,code,call,body.compact_at(id_at(i+1)),Projection::Statement,prepared.values,&projected_at);
            }
            const bool result_used=!text.empty();
            if (!result_used && prepared.remove_rows) {
                text=render_call_site(image,code,call,true,statement,update_expression,false,prepared.values);
                // This standalone replacement has no op pointer. Retain the
                // exact machine CALL anchor, not an address parsed from text.
                projected_at=UINT32_MAX;
                const auto site=code.ops.find(call.rva);
                if (!text.empty() && site!=code.ops.end() && &site->second==call.op &&
                    (direct_page_call(image,code,site->second) ||
                     (!site->second.direct && selected_call(image,site->first,site->second,&code.transfers))))
                    projected_at=site->first;
            }
            if (result_used || (prepared.remove_rows && !text.empty())) {
                if (call.compact_label) text.insert(0,"L"+hex_rva(call.rva)+": ");
                BodyRow merged{.rva=call.rva,.kind=BodyRowKind::Text,.saved_input=call.saved_input,
                               .indented=call.indented,.op=nullptr,.text=std::move(text)};
                body.include_source(merged,id);
                if (result_used) body.include_source(merged,id_at(i+1));
                if (prepared.remove_rows) {
                    if (projected_at!=UINT32_MAX) {
                        const auto known=code.known_calls.find(projected_at);
                        if (known!=code.known_calls.end() &&
                            (local_setters || known->second.wide || (known->second.literals && known->second.literals->stack_addresses)))
                            body.projected_setups.push_back({projected_at,prepared.copies,std::move(prepared.values)});
                    }
                    rows.materialize();
                    auto &index=rows.ids;
                    auto next=kept-n;
                    for (auto j=kept-n;j<kept;++j) {
                        const auto back=kept-1-j;
                        if (prepared.remove_rows&(1u<<back)) {
                            merged.saved_input|=preceding[back]->saved_input;
                            body.include_source(merged,index[j]);
                        } else index[next++]=index[j];
                    }
                    kept=next;
                }
                const auto input=id;
                const auto test=result_used ? id_at(i+1) : UINT32_MAX;
                id=rows.add(std::move(merged));
                body.project_call(body.alternatives.back(),projected_at,input,test);
                if (result_used) ++i;
            }
        }
        const auto &row=body.compact_at(id);
        if (!dispatch_only && !calls_only && kept && row.op && row.op->fixed_index)
            trim_index_setup(code,rows,row);
        rows.assembly_changed|=kept!=i || id!=id_at(i);
        rows.keep(id);
        return i+1-start;
    });
}

// Exact on short bodies. On longer bodies each sampled row represents a
// disjoint interval; the estimate weights all intervals by their actual size.
// Sampling chooses the display form only. It never limits discovery or output.
template <class Iterator, class Cost>
std::size_t sampled_cost(Iterator it, std::size_t size, std::size_t budget, Cost cost,
                         std::size_t stop=SIZE_MAX) {
    // Every displayed row costs at least its separator. Stop formatting
    // as soon as even that lower bound decides the representation.
    if (size>=stop) return stop;
    const auto samples = std::min(size,budget);
    std::size_t previous = 0, total = 0;
    for (std::size_t i = 0; i < samples; ++i) {
        const auto begin = i * size / samples, end = (i + 1) * size / samples;
        const auto middle = begin + (end - begin) / 2;
        std::advance(it, middle - previous);
        previous = middle;
        total += (end - begin) * cost(*it);
        if (total+(size-end)>=stop) return stop;
    }
    return total;
}

std::size_t line_cost(std::string_view text) {
    // A closing bracket, brace or parenthesis commonly absorbs the following
    // line break. Charge this the same way for assembly and lifted rows.
    return estimate(text)+unsigned(text.empty() || std::string_view("])}").find(text.back())==text.npos);
}

bool prefer_assembly(const Image &image, const FunctionCode &code, FunctionBody &body) {
    if (!body.prefer_assembly.has_value()) {
        const auto row_cost = [&](BodyRow &row) {
            // The assembly view states this gap only in its scope. Retain
            // the explicit continuation in the expression view without
            // charging the same scope deficiency as another instruction.
            if (row.kind==BodyRowKind::Text && code.partial=="extent ends at fall-through" &&
                row.rva==code.ops.rbegin()->first && row.text.starts_with("/* falls through to +0x"))
                return std::size_t{};
            if (row.kind==BodyRowKind::CallSetup || row.kind==BodyRowKind::ForwardCall) {
                // Score a structured call with the same evidence as its
                // physical snapshot. Extra inputs and previews can enrich
                // that row without deciding the view of the entire body.
                auto plain=row;
                plain.preview_input=0;
                plain.text.clear();
                const auto ip=plain.kind==BodyRowKind::CallSetup ?
                    std::next(code.ops.find(plain.rva),plain.count)->first : plain.rva;
                const auto call=code.known_calls.find(ip);
                if (call!=code.known_calls.end() && call->second.observed) {
                    const auto baseline=render_call_site(image,code,plain,true,statement,update_expression,false,{},false);
                    const auto with_inputs=render_row(image,code,body,plain,true);
                    return std::min(line_cost(baseline),line_cost(with_inputs));
                }
                if (row.preview_input) return line_cost(render_row(image,code,body,plain,true));
            }
            return line_cost(render_row(image,code,body,row,true));
        };
        const auto assembly_cost=[&](const auto &op) {
            auto text=instruction_text(intel_decoder().formatter,image,op.first,op.second,true);
            append_transfer(code.transfers,op.first,text);
            if (op.second.no_return && op.second.ins.meta.category==ZYDIS_CATEGORY_CALL) text+=" ; noreturn";
            return line_cost(text);
        };
        const auto rows=body.compact_rows.empty() ? body.rows.size() : body.compact_rows.size();
        // A new page carries its own address, cursor and scope reference.
        const auto pages=[](std::size_t n){return n ? 28*((n-1)/default_native_limit) : 0;};
        const bool refine=std::max(rows,code.ops.size())>32;
        auto costs=[&](std::size_t budget,bool final) {
            auto pseudo=body.compact_rows.empty() ? sampled_cost(body.rows.begin(),rows,budget,row_cost) :
                sampled_cost(body.compact_rows.begin(),rows,budget,[&](auto i){return row_cost(body.compact_at(i));});
            // Scope metadata describes the listing. Compare the two
            // bodies without charging an extra instruction for it.
            pseudo+=pages(rows);
            const auto fixed=body.assembly_anchor_cost+pages(code.ops.size());
            // The first sample may still trigger a second pass while the
            // two costs are within a quarter of the larger one.
            const auto stop=final ? pseudo : 4*pseudo/3+1;
            const auto assembly=sampled_cost(code.ops.begin(),code.ops.size(),budget,assembly_cost,
                                             stop>fixed ? stop-fixed : 0);
            return std::pair{pseudo,assembly+fixed};
        };
        auto [pseudo,assembly]=costs(32,!refine);
        const auto largest=std::max(pseudo,assembly);
        if (refine && largest-std::min(pseudo,assembly)<=largest/4) {
            // Prologues, cold paths and register saves can skew a small
            // sample in either direction. Resolve close calls more precisely.
            std::tie(pseudo,assembly)=costs(512,true);
        }
        body.prefer_assembly = assembly<pseudo;
    }
    return *body.prefer_assembly;
}

// Use the neighbouring anchors in the complete view, not just this page.
// At a shared RVA (label plus statement) the first row owns the exact
// note, the last owns the following folded instructions.
template<class Anchor>
void row_comments(const Project &notes,const FunctionCode &code,NativeLine &line,
                  std::size_t i,std::size_t size,Anchor anchor,std::uint32_t split=0) {
    const auto ip=anchor(i);
    const bool earlier=ip<split;
    const auto first=i && (!split || (anchor(i-1)<split)==earlier) ? std::uint64_t(ip)+(anchor(i-1)==ip) :
                     !split || earlier ? code.ops.begin()->first : split;
    const auto after=i+1<size && (!split || (anchor(i+1)<split)==earlier) ?
                     std::uint64_t(anchor(i+1))+(anchor(i+1)==ip) :
                     earlier ? split : std::uint64_t(code.ops.rbegin()->first)+1;
    notes.append_comments(line,code,ip,first,after);
}

// A simple comparison in a generated test needs no surrounding spaces.
// Keep the separators between clauses and leave the action alone.
// Quoted text and symbol annotations are never formatting input.
void append_test(std::string &out,std::string_view test,bool compact) {
    if (!compact || test.find_first_of("\"'")!=test.npos || test.find(" -> ")!=test.npos ||
        test.find("/*")!=test.npos) {
        out+=test;
        return;
    }
    const auto word=[](char c) {
        return (c>='0' && c<='9') || (c>='a' && c<='z') || (c>='A' && c<='Z') || c=='_';
    };
    std::size_t start=0;
    unsigned depth=0;
    for (std::size_t i=0;i<test.size();++i) {
        const auto c=test[i];
        if (c=='(') ++depth;
        else if (c==')') {
            if (!depth) break;
            --depth;
        } else if (c==' ' && i && i+3<test.size()) {
            const auto op=test[i+1];
            if (op!='=' && op!='!' && op!='<' && op!='>') continue;
            const bool pair=test[i+2]=='=';
            if (!pair && (op=='=' || op=='!')) continue;
            const auto end=i+2+pair;
            if (end+1>=test.size() || test[end]!=' ') continue;
            const char before=test[i-1],after=test[end+1];
            if ((!word(before) && before!=')' && before!=']') || (!word(after) && after!='[')) continue;
            out+=test.substr(start,i-start);
            out+=test.substr(i+1,end-i-1);
            i=end;
            start=i+1;
        }
    }
    out+=test.substr(start);
}

// The brace separates a test from its body in compact sessions. Keep
// parentheses around inline guards, where there is no brace.
void append_block(std::string &out,std::string_view text,bool compact) {
    if (text=="while (true) {") {
        out+="loop {";
        return;
    }
    const bool latch=text.starts_with("} while (") && text.ends_with(')');
    const bool block=text.ends_with(") {") &&
        (text.starts_with("if (") || text.starts_with("while (") || text.starts_with("} else if ("));
    if (!latch && !block) {
        if (text.starts_with("if (")) {
            out+="if (";
            append_test(out,text.substr(4),compact);
        } else out+=text;
        return;
    }
    const auto open=text.find('(');
    out.append(text.substr(0,open));
    append_test(out,text.substr(open+1,text.size()-open-(latch ? 2 : 4)),compact);
    if (block) out+=" {";
}

// Keep one copy of each direct call annotation on this page. Store
// offsets into the growing answer, never mutate the cached row. A name
// change or a hash collision just prints the annotation again.
struct PageCalls {
    display::ImportAnnotations imports;
    struct Seen {
        std::size_t offset=0,length=0;
    };
    std::array<Seen,32> names{};
    void append(std::string &out,std::string_view text,std::uint32_t target) {
        const auto arrow=text.find(' ',8);
        if (arrow!=text.npos && text.substr(arrow).starts_with(" -> ")) {
            const auto prefix=text.substr(0,text.find(" [",arrow+4));
            auto &seen=names[(target>>3)%names.size()];
            // The prefix includes the full RVA. Preserve argument setup
            // and noreturn markers, including when the arguments differ.
            if (seen.length==prefix.size() && std::string_view(out).substr(seen.offset,seen.length)==prefix) {
                out+=text.substr(0,arrow);
                out+=text.substr(prefix.size());
                return;
            }
            seen={out.size(),prefix.size()};
        }
        out+=text;
    }
};

// For an implicit page, retain the same amount of ordinary body after
// the shorter entry. Spend spare rows on reaching a first decision and,
// if possible, its first action. Explicit pages always use their limit.
bool preview_decision(const BodyRow &row) {
    if (row.kind==BodyRowKind::Text)
        return row.text.starts_with("if (") || row.text.starts_with("while (") ||
               row.text.starts_with("goto ") || row.text.find("call(")!=std::string::npos;
    if (row.kind==BodyRowKind::SwitchPage || row.conditional() || row.compact_exit() ||
        row.kind==BodyRowKind::CallSetup || row.kind==BodyRowKind::ForwardCall ||
        row.kind==BodyRowKind::ReturnValue || row.kind==BodyRowKind::FloatReturn) return true;
    if (!row.op) return false;
    const auto cat=row.op->ins.meta.category;
    return cat==ZYDIS_CATEGORY_CALL || cat==ZYDIS_CATEGORY_UNCOND_BR || cat==ZYDIS_CATEGORY_RET;
}

// Only a physical E8 with the same target as the source query can
// redirect a page. Never match names or addresses in rendered text.
auto direct_site(const Image &image,const FunctionCode &code,BodyFormat format) {
    const auto it=code.ops.find(format.call_site);
    if (it==code.ops.end()) return it;
    const auto &op=it->second;
    if (format.require_call) return selected_call(image,format.call_site,op,&code.transfers) ? it : code.ops.end();
    if (!direct_page_call(image,code,op) ||
        (format.direct_ref_target && op.direct!=format.direct_ref_target) ||
        (format.overview && image.is_elf() && !import_thunk_name(image,*op.direct).empty()))
        return code.ops.end();
    return it;
}

std::optional<std::size_t> direct_call_row(const Image &image,const FunctionCode &code,
                                          FunctionBody &body,BodyFormat format,NativeMode mode) {
    if (mode==NativeMode::Decompile && format.focus_source)
        return source_body_row(code,body,format.call_site,false);
    const auto site=direct_site(image,code,format);
    if (site==code.ops.end()) {
        if (format.focus_source) return source_body_row(code,body,format.call_site,true);
        return {};
    }
    // A single fallthrough statement can live inside the Jcc itself,
    // without an inline_action row. Check the same physical successor
    // used to render that guard, including a comparison before the Jcc.
    const FunctionOp *guard=nullptr;
    if (site!=code.ops.begin()) {
        const auto &[ip,op]=*std::prev(site);
        if (op.inline_guard && ip+op.ins.length==site->first) guard=&op;
    }
    auto contains=[&](const BodyRow &row) {
        return row.op==&site->second || body.projects(row,format.call_site) ||
               (guard && row.op==guard && row.conditional() && !row.has_action());
    };
    std::optional<std::size_t> found;
    for (std::size_t i=0,size=body.view_size(true);i<size;++i) {
        const auto &row=body.view_at(true,i);
        if (!contains(row) && !(row.has_action() && contains(body.compact_at(row.inline_action-1)))) continue;
        if (found) return {};
        found=i;
    }
    return found;
}

// Two calls, including two invocations of the same target, may share a
// short-circuit condition. A one-row selection can recover the requested
// value from the original input and comparison without parsing that text.
std::string predicate_operand(const Image &image,const FunctionCode &code,FunctionBody &body,
                              const BodyRow &row,std::uint32_t site,FocusedCall &focus) {
    auto i=row.projected_calls;
    // A final call without an input/test pair is the guarded action.
    // It must not turn a single tested call into a multi-call predicate.
    if (i && body.projected_sites[i-1].input==UINT32_MAX) i=body.projected_sites[i-1].previous;
    if (!i || !body.projected_sites[i-1].previous) return {};
    const auto size=body.rows.size()+body.alternatives.size();
    while (i) {
        const auto &item=body.projected_sites[i-1];
        if (item.site==site && item.input<size && item.test<size) {
            const auto &input=body.compact_at(item.input),&test=body.compact_at(item.test);
            if (test.predicate_call(code,&input)==site) {
                auto gate=test;
                gate.inline_action=0;
                gate.structure(RegionForm::If);
                auto value=projected_call(image,code,input,gate,Projection::Operand,{},nullptr,&focus);
                if (!value.empty()) return value;
                focus.saved=false;
                return projected_call(image,code,input,gate,Projection::Operand);
            }
        }
        i=item.previous;
    }
    return {};
}

// Recover a compact call that consumed setup rows. Only replay when
// its ordinary spelling matches the saved statement in full.
std::string focused_call_text(const Image &image,const FunctionCode &code,FunctionBody &body,
                       const BodyRow &row,std::uint32_t site,FocusedCall &focus) {
    if (row.kind!=BodyRowKind::Text || !row.projected_calls) return {};
    const auto &item=body.projected_sites[row.projected_calls-1];
    const auto size=body.rows.size()+body.alternatives.size();
    if (item.site!=site || item.previous || item.input>=size ||
        (item.test!=UINT32_MAX && item.test>=size)) return {};
    const auto &call=body.compact_at(item.input);
    if (!call.op || (call.kind!=BodyRowKind::ForwardCall && call.kind!=BodyRowKind::CallSetup)) return {};
    const auto render=[&](FocusedCall *active,std::span<const std::string> inputs) {
        auto value=item.test==UINT32_MAX ?
            render_call_site(image,code,call,true,statement,update_expression,false,inputs,true,active) :
            projected_call(image,code,call,body.compact_at(item.test),Projection::Statement,inputs,nullptr,active);
        if (!value.empty() && call.compact_label) value.insert(0,"L"+hex_rva(call.rva)+": ");
        return value;
    };
    const auto setup=std::ranges::find(body.projected_setups,site,&FunctionBody::ProjectedSetup::site);
    std::span<const std::string> inputs;
    if (setup!=body.projected_setups.end()) inputs=setup->inputs;
    if (render(nullptr,inputs)!=row.text) return {};
    if (setup!=body.projected_setups.end()) focus.projected_copies=setup->copies;
    return render(&focus,inputs);
}

// MOV reg,[rip+iat] often separates a literal setter from the CALL.
// Report only physical writes missing from this one-row selection. An
// imported name does not establish a prototype or a callee-side read.
std::string import_register_literals(const Image &image,const FunctionCode &code,
                                    decltype(FunctionCode::ops)::const_iterator site,std::uint32_t row_start) {
    const auto proof=code.transfers.find(site->first);
    if (proof==code.transfers.end() || !proof->second.register_import || code.automatic_types ||
        !code.partial.empty() || code.inferred || code.known_calls.contains(site->first)) return {};
    constexpr ZydisRegister regs[]={ZYDIS_REGISTER_RCX,ZYDIS_REGISTER_RDX,ZYDIS_REGISTER_R8,ZYDIS_REGISTER_R9};
    CallWrites writes;
    const auto literals=nearby_call_literals(image,code,site,regs,15,&writes);
    std::string out;
    for (unsigned i=0;i<writes.gpr.size();++i) {
        const auto ip=writes.gpr[i];
        if (!ip || ip>=row_start || !(literals.mask&(1u<<i))) continue;
        const auto &op=code.ops.at(ip);
        if (op.names || !direct_gpr_literal(op.ins,op.ops)) continue;
        out+=out.empty() ? " [prior " : ",";
        out+=ZydisRegisterGetString(op.ops[0].reg.value);
        const auto value=literals.values[i];
        out+="="+(value<1000 ? std::to_string(value) : "0x"+hex_rva(value))+"@+0x"+hex_rva(ip);
    }
    if (!out.empty()) out+="]";
    return out;
}

NativeAnswer body_page(const Image &image, const FunctionCode &code, FunctionBody &body, std::string scope,
                       NativeMode mode, std::size_t limit, std::size_t skip,BodyFormat format,bool preview=false,unsigned outline_count=0,
                       const FunctionCode *neighbours=nullptr) {
    NativeAnswer answer;
    answer.scope = "pseudo-C" + scope;
    // A single selected call has its own context. In particular the
    // caller's tentative return width must not look like a callee fact.
    // Ordinary pages keep a stable scope as the reader moves through them.
    const bool selected=format.require_call && !skip && limit==1 &&
        mode==NativeMode::Explain && !image.project && !format.overview;
    const bool single=selected && format.terse;
    bool saved_input=false;
    auto saved=[&] {
        if (!saved_input) answer.scope+=image.sysv_abi() ? "; assumes SysV callee-save" : "; assumes Win64 callee-save";
        saved_input=true;
    };
    const auto describe=[&](std::string_view text,bool raw) {
        // saved_bases covers the whole function. Its object names and
        // indirect targets are visible as argN or entry.reg. A selected
        // row still qualifies its own saved copies and frames separately.
        if ((code.object_bases || code.saved_bases) &&
            (!single || text.find("arg")!=text.npos || text.find("entry.")!=text.npos)) {
            if (single && code.saved_bases) saved();
            if (code.object_bases) answer.scope+=image.sysv_abi() ? "; SysV integer inputs" : "; Win64 inputs";
        }
        if (body.stack_depth && mode==NativeMode::Explain &&
            (!single || text.find("rsp")!=text.npos || text.find("esp")!=text.npos))
            answer.scope+="; rsp=entry.rsp-"+std::to_string(body.stack_depth);
        if (body.candidate_bits && (!single || text.find("return ")!=text.npos))
            answer.scope+=body.candidate_bits==8 ? "; AL result?" :
                          body.candidate_bits==32 ? "; EAX result?" : "; RAX result?";
        if (raw) answer.scope+="; inline assembly";
    };
    if (!single) describe({},body.uses_assembly(mode==NativeMode::Explain));
    const bool compact=mode==NativeMode::Explain;
    const bool grouped=compact && !body.compact_rows.empty();
    const auto size=body.view_size(compact);
    const auto row_at=[&](std::size_t i) -> BodyRow & { return body.view_at(compact,i); };
    auto first = std::min(skip, size);
    auto end = first + std::min(limit, size - first);
    auto ordinary=end;
    if (preview && end<size) {
        // An outline already has its own budget for the original entry.
        // Only charge copies that fit in the remaining preview. A group
        // straddling its end still displays every assignment.
        if (!format.overview) ordinary-=std::min<std::size_t>(end-first,body.entry_savings);
        if (grouped) for (auto i=first;i<ordinary;++i) {
            const auto &row=row_at(i);
            if (row.kind==BodyRowKind::MoveList && row.op->ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                row.op->ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER)
                ordinary-=std::min<std::size_t>(ordinary-i-1,row.count-1);
        }
    }
    if (ordinary<end && end>first) {
        auto stop=std::max(ordinary,first+1);
        for (auto i=first;i<end;++i) {
            const auto &row=row_at(i);
            if (!preview_decision(row)) continue;
            const auto action=i+1<end && row_at(i+1).indented>row.indented;
            stop=std::max(stop,i+1+action);
            break;
        }
        if (stop<end) {
            end=stop;
            answer.preview_body_rows=static_cast<std::uint32_t>(end-first);
        }
    }
    if (format.overview || (preview && end<size)) {
        for (auto i=first;i<end;++i) {
            const auto &row=row_at(i);
            if (row.kind!=BodyRowKind::SwitchPage) continue;
            const auto &table=code.switches.at(row.rva);
            if (format.overview) {
                if (table.case_pages.size()<default_native_limit) continue;
            } else {
                // The first page would otherwise contain mostly labels.
                // Anchor the summary at the transfer for @1[index] and
                // leave every mapping, including the first, for next.
                if (i==first || row.first_case || (table.case_pages.empty() &&
                    (i<ordinary || table.distinct_targets<4))) continue;
                std::string text=table.prefix ? "known slots " : table.possible() ? "possible table " : "switch ";
                text+=table.selector+"[0.."+std::to_string(table.targets.size()-1)+"]";
                if (table.distinct_targets!=table.targets.size())
                    text+=" ("+std::to_string(table.distinct_targets)+" targets)";
                if (table.otherwise) text+=", default +0x"+hex_rva(*table.otherwise);
                answer.lines.push_back({row.rva,std::move(text)});
                answer.outline_rows=1;
            }
            answer.preview_body_rows=static_cast<std::uint32_t>(i-first);
            end=i;
            break;
        }
    }
    // Select an already planned ordinary page, never an isolated
    // fragment that would discard the caller's argument preparation.
    std::size_t focused_row=size;
    std::string prior_call_copies;
    std::string prior_literals;
    FocusedCall focus;
    if (selected && !neighbours && !code.windowed) focus.caller=&body;
    if (selected && image.is_elf()) focus.site=format.call_site;
    if (format.call_site!=UINT32_MAX && !first && limit && (end<size || format.require_call)) {
        const auto at=direct_call_row(image,code,body,format,mode);
        if (!at && format.require_call) return no_call_page();
        if (at && (*at>=end || (selected && neighbours && !*at))) {
            focused_row=*at;
            // The outline consumes rows only on the first page.
            limit+=outline_count;
            first=focused_row<end ? 0 : end+((focused_row-end)/limit)*limit;
            end=first+std::min(limit,size-first);
            answer.lines.clear();
            answer.outline_rows=0;
            answer.preview_body_rows.reset();
            answer.selected_page_skip=static_cast<std::uint32_t>(first);
            const auto &row=row_at(focused_row);
            if (!row.has_action() && image.sysv_abi() && row.region==RegionForm::None &&
                (!format.focus_source || direct_site(image,code,format)!=code.ops.end())) {
                std::array<const BodyRow *,8> earlier;
                const auto n=std::min(first,earlier.size());
                for (std::size_t k=0;k<n;++k) earlier[k]=&row_at(first-n+k);
                prior_call_copies=focused_call_copies(image,code,format.call_site,std::span(earlier).first(n));
            } else if (selected && !image.sysv_abi()) {
                // A guard may contain a call of its own. Attach earlier
                // writes only to the selected action, before both rows.
                const auto &action=row.has_action() ? body.compact_at(row.inline_action-1) : row;
                const auto site=code.ops.find(format.call_site);
                if (site!=code.ops.end() && !site->second.direct && action.op==&site->second)
                    prior_literals=import_register_literals(image,code,site,std::min(row.rva,action.rva));
                else if (!row.has_action() || (site!=code.ops.end() && action.op==&site->second)) {
                    // A loop condition can be anchored after the call it
                    // folds. Do not repeat its own setup as prior writes.
                    auto start=std::min(row.rva,action.rva);
                    for (auto i=row.projected_calls;i && start>format.call_site;) {
                        const auto &item=body.projected_sites[i-1];
                        if (item.site==format.call_site && item.input<body.rows.size()+body.alternatives.size())
                            start=std::min(start,body.compact_at(item.input).rva);
                        i=item.previous;
                    }
                    prior_literals=focused_call_literals(image,neighbours ? *neighbours : code,body,
                                                         format.call_site,start,focus,false,0,statement);
                }
            }
        }
    }
    answer.limited = end < size;
    if (first == end)
        return answer;
    const auto *notes=comments(image);
    const display::NoteOwners owners(image.legacy_text ? nullptr : notes,size,row_at);
    std::size_t block_start=first;
    answer.lines.emplace_back(NativeLine{row_at(first).rva,{}});
    PageCalls calls;
    BodyRow decorated{};
    const bool brief_calls=mode==NativeMode::Explain && !image.project && code.transfers.empty();
    if (!single && code.saved_bases) saved();
    for (auto i = first; i < end; ++i) {
        auto &row = row_at(i);
        if (format.split_blocks && i!=first && display::new_block(answer.lines.back().text,row,i-block_start,mode==NativeMode::Explain)) {
            answer.lines.emplace_back(NativeLine{row.rva,{}});
            // PageCalls stores offsets into one output string, never across blocks.
            calls={};
            block_start=i;
        }
        auto &line=answer.lines.back();
        if (row.saved_input || (mode==NativeMode::Explain && row.has_action() &&
            body.compact_at(row.inline_action-1).saved_input)) saved();
        const auto &input=selected && row.has_action() ? body.compact_at(row.inline_action-1) : row;
        bool direct_input=input.kind==BodyRowKind::ForwardCall || input.kind==BodyRowKind::CallSetup;
        if (direct_input && &input!=&row) {
            const auto at=code.ops.find(format.call_site);
            direct_input=at!=code.ops.end() && input.op==&at->second;
        }
        if (selected && (direct_input || row.projected_calls))
            focus.origins=focused_origins(image,code,body,format.call_site);
        if (format.require_call && !skip && limit==1 && !image.project && row.projected_calls) {
            auto operand=predicate_operand(image,code,body,row,format.call_site,focus);
            if (!operand.empty()) {
                line.rva=format.call_site;
                line.text=std::move(operand);
                if (single) describe(line.text,false);
                if (focus.saved) saved();
                if (format.source_map) map_body_row(answer,code,body,row,true,line.text,&focus,format.call_site);
                answer.scope+="; predicate operand";
                return answer;
            }
        }
        if (i != block_start)
            line.text += '\n';
        const auto row_start=line.text.size();
        if (row.indented)
            line.text.append(mode==NativeMode::Explain ? row.indented-unsigned(body.dedent) :
                             image.legacy_text ? 2u*row.indented : row.indented,' ');
        if (!compact && row.ordered_label) line.text+="L"+hex_rva(row.rva)+": ";
        // Keep new string evidence out of call projection, condition folding,
        // view choice and the shared cache. Only decorate a surviving row.
        // A single call has no preceding setup in view. Keep any
        // incoming-register or frame proof out of the shared row cache.
        // A positional call has already consumed the copy. On a page
        // containing only that call, keep the load or address which
        // defined its source. Never add a second read to a full body.
        if (selected && i && focus.site==format.call_site && direct_input && &input==&row &&
            row.kind==BodyRowKind::CallSetup && row.compact_count==1 && !row.compact_label) {
            const auto &prior=row_at(i-1);
            if (chained_call_input(code,prior,row,true)) focus.argument_source=&prior;
        }
        const bool detail=focus.argument_source || focus.origins || focus.addresses || focus.present || (selected && [&] {
            if (focus.grouped_store || !focus.scalars.empty() || focus.copied ||
                focus.image_addresses || focus.computed) return true;
            const auto site=code.known_calls.find(format.call_site);
            if (site==code.known_calls.end()) return false;
            const auto &info=site->second;
            if (info.sysv && !info.sysv->constants.empty()) return true;
            if (info.literals && info.literals->stack_addresses) return true;
            if (info.negative_literals) return true;
            // The focused row can place independent stores and immediate
            // assignments at their argument positions, even without origins.
            if (info.sequence_setup && !info.incomplete &&
                (info.stack[0] || (!image.sysv_abi() && info.literals))) return true;
            // A focused stack constant has a physical store width even
            // when this call has no frame addresses or incoming copies.
            return info.prepared_values && std::ranges::any_of(*info.prepared_values,
                       [](const auto &value){return value.write_bits || value.writer;});
        }());
        const bool decorate=(row.kind==BodyRowKind::CallSetup && row.late_preview) || (detail && direct_input);
        if (decorate) {
            decorated=row;
            if (row.late_preview) decorated.preview_input=row.late_preview;
            decorated.text.clear();
        }
        const auto &original=render_row(image,code,body,decorate ? decorated : row,mode==NativeMode::Explain,detail ? &focus : nullptr);
        std::string projected_move;
        if (detail) projected_move=focused_call_text(image,code,body,row,format.call_site,focus);
        if (focus.saved && (decorate || !projected_move.empty() || !prior_literals.empty())) saved();
        if (brief_calls && !format.terse && row.kind==BodyRowKind::MoveList &&
            !row.has_action() && row.region==RegionForm::None && !row.compact_label && !row.compact_exit())
            if (const auto slots=entry_move_list(code,body,row))
                projected_move=move_list(image,code,row,slots);
        const auto &text=projected_move.empty() ? original : projected_move;
        const auto append=[&](std::string_view part) {
            if (format.terse && mode==NativeMode::Explain && (row.kind==BodyRowKind::Text || row.conditional()))
                append_block(line.text,part,!image.project);
            else if (mode==NativeMode::Decompile && !image.legacy_text && !image.project &&
                     row.conditional() && part.starts_with("if (")) {
                line.text+="if(";
                if (part.ends_with(") {")) {
                    append_test(line.text,part.substr(4,part.size()-6),true);
                    line.text+='{';
                } else append_test(line.text,part.substr(4),true);
            } else line.text+=part;
            // Keep the shared render cache and the page/assembly cost unchanged.
            if (mode==NativeMode::Explain && !format.terse &&
                row.kind==BodyRowKind::Statement && row.op && row.op->scalar_input &&
                row.count==1 && row.compact_count==1 && !row.compact_exit() && !row.compact_label &&
                !image.project && image.is_elf() && !row.op->names &&
                image.symbols->scalar_candidate(image) && !code.transfers.contains(row.rva)) {
                const auto it=code.ops.find(row.rva);
                if (it==code.ops.end() || &it->second!=row.op) return;
                const auto &src=row.op->ops[1];
                if (auto at=xref::static_address(image,row.rva,row.op->ins,src))
                    if (auto value=image.symbols->file_scalar(image,*at,src.size))
                        line.text.append(" /* file ").append(value->literal).append(" */");
            }
        };
        auto &action=brief_calls && row.has_action() ? body.compact_at(row.inline_action-1) : row;
        if (mode == NativeMode::Decompile && row.kind == BodyRowKind::Assembly) {
            std::string atomic;
            if (!image.legacy_text && !image.is_macho() && !image.project && row.op && row.count==1)
                atomic=display::locked_statement(*row.op,[&](unsigned k) {
                    return value(image,row.rva,*row.op,row.op->ops[k],row.op->ops[0].size);
                });
            if (atomic.empty()) line.text.append("asm { ").append(text).append(" }");
            else line.text+=atomic;
        }
        else if (!compact && !image.project && !image.legacy_text && !image.is_macho() &&
                 row.op && row.op->direct && row.op->ins.mnemonic==ZYDIS_MNEMONIC_CALL &&
                 text.starts_with("call(image+0x"))
            calls.imports.append(line.text,text,*row.op->direct);
        else if (brief_calls && action.op && action.op->direct && action.op->ins.mnemonic==ZYDIS_MNEMONIC_CALL) {
            // An inline guard and its action can have different cache
            // histories. Use the actual action, never parse the condition.
            const auto &call=(&action==&row) ? text : !focus.inline_call.empty() ? focus.inline_call :
                render_row(image,code,body,action,true);
            if (call.starts_with("call +0x") && text.ends_with(call)) {
                if (text.size()>call.size()) append(std::string_view(text).substr(0,text.size()-call.size()));
                calls.append(line.text,call,*action.op->direct);
            } else append(text);
        } else append(text);
        if (row.kind==BodyRowKind::Statement && row.late_preview && row.op &&
            row.op->ins.mnemonic==ZYDIS_MNEMONIC_LEA)
            if (auto at=xref::static_address(image,row.rva,row.op->ins,row.op->ops[1]))
                line.text.append(" /* ").append(image.literal(*at)).append(" */");
        if (i==focused_row && !prior_call_copies.empty() && text.starts_with("call ") && text.find('\n')==text.npos)
            line.text+=prior_call_copies;
        if (i==focused_row && !prior_literals.empty() && text.find('\n')==text.npos)
            line.text+=prior_literals;
        if (single) {
            const auto raw=[](const BodyRow &r){return r.kind==BodyRowKind::Assembly || r.short_assembly();};
            describe(line.text,raw(row) || (row.has_action() && raw(body.compact_at(row.inline_action-1))));
        }
        if (!image.legacy_text && row.op && row.count==1 && !row.late_preview && !row.preview_input &&
            line.text.find("/*",row_start)==std::string::npos) {
            if (auto note=display::operand_preview(image,row.rva,*row.op); !note.empty())
                line.text.append(" /* ").append(note).append(" */");
        }
        if (notes) {
            if (image.legacy_text)
                row_comments(*notes,code,line,i,size,[&](std::size_t j){return row_at(j).rva;},body.split_entry);
            else owners.append(*notes,code,line,row.rva,i);
        }
        if (format.source_map)
            map_body_row(answer,code,body,row,mode==NativeMode::Explain,std::string_view(line.text).substr(row_start),
                         selected ? &focus : nullptr);
    }
    return answer;
}
} // namespace

// Shared single-instruction formatter, without whole-body substitutions.
std::string slice_assignment(const Image &image,std::uint32_t pc,const FunctionOp &op) {
    if (op.ins.mnemonic==ZYDIS_MNEMONIC_TEST || op.ins.mnemonic==ZYDIS_MNEMONIC_CMP)
        return std::string("flags=")+ZydisMnemonicGetString(op.ins.mnemonic)+"("+
               value(image,pc,op,op.ops[0],op.ops[0].size)+","+value(image,pc,op,op.ops[1],op.ops[0].size)+")";
    return format_statement(image,pc,op,true,false,true);
}

// The two rows are consecutive *on this arm*. An unconditional edge
// may connect them, and other arms may share the second operation.
// Preserve the load's PC and check the temporary beyond the actual use.
std::string dispatch_update(const Image &image,const FunctionCode &code,const BodyRow &load,const BodyRow &use) {
    const auto pointer=load.kind==BodyRowKind::PointerLoad;
    if ((!pointer && load.kind!=BodyRowKind::Statement) || use.kind!=BodyRowKind::Statement ||
        load.saved_input || use.saved_input || load.compact_count!=1 || use.compact_count!=1 ||
        !load.op || !use.op || load.op->names || use.op->names) return {};
    const auto &a=*load.op,&b=*use.op;
    const auto op=compound_operator(b.ins.mnemonic);
    if (a.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || !op || b.ins.operand_count_visible!=2 ||
        a.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || a.ops[1].type!=ZYDIS_OPERAND_TYPE_MEMORY ||
        b.ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || b.ops[1].reg.value!=a.ops[0].reg.value ||
        b.ops[0].size!=a.ops[0].size || a.ops[0].size<32 || b.object_inputs[1]) return {};
    const auto tmp=full_register(a.ops[0].reg.value);
    const auto &dst=b.ops[0];
    if (tmp==ZYDIS_REGISTER_RSP || uses_address(dst,tmp) ||
        (dst.type==ZYDIS_OPERAND_TYPE_REGISTER && full_register(dst.reg.value)==tmp) ||
        !dead_after_arm(image,code,use.rva+b.ins.length,tmp)) return {};
    std::string base;
    auto pc=load.rva;
    if (pointer) {
        const auto &first=code.ops.find(pc)->second;
        if (first.names || first.ins.mnemonic!=ZYDIS_MNEMONIC_MOV ||
            first.ops[1].type!=ZYDIS_OPERAND_TYPE_MEMORY) return {};
        base=value(image,pc,first,first.ops[1],64);
        pc+=first.ins.length;
    }
    return value(image,use.rva,b,dst)+op+"="+value(image,pc,a,a.ops[1],dst.size,base);
}

std::string full_case_operation(const Image &image,const FunctionCode &code,FunctionBody &body,BodyRow row) {
    const auto &text=render_row(image,code,body,row,false);
    return row.kind==BodyRowKind::Assembly ? "asm { "+text+" }" : text;
}

std::string compact_operation(const Image &image,const FunctionCode &code,FunctionBody &body,BodyRow row) {
    return render_row(image,code,body,row,true);
}

std::string branch_expression(const Image &image,const FunctionCode &code,const BodyRow &test,
                              bool taken,const BodyRow *input) {
    auto gate=test;
    gate.structure(taken ? RegionForm::Taken : RegionForm::If);
    if (!input) return render_condition(image,code,gate,true,{},true);
    const auto &op=*input->op;
    const auto m=op.ins.mnemonic;
    if (m==ZYDIS_MNEMONIC_CALL) return projected_call(image,code,*input,gate,Projection::Predicate);
    // A private load on a short-circuit arm can be part of its predicate.
    // Keep the assignment: subsequent blocks can still read the destination.
    // Use only comparisons where the text evaluates it exactly once.
    if (input->kind!=BodyRowKind::Statement || input->count!=1 || input->compact_count!=1 ||
        input->compact_exit() || input->compact_label || input->region!=RegionForm::None ||
        (m!=ZYDIS_MNEMONIC_MOV && !extending_move(m) && m!=ZYDIS_MNEMONIC_LEA) ||
        op.ins.operand_count_visible!=2 || (op.ins.attributes&special_prefix) ||
        op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.ops[0].size<32 ||
        input->rva+op.ins.length!=gate.rva || gate.kind!=BodyRowKind::Condition ||
        !gate.op->comparisons || gate.op->pair!=FunctionOp::Single || gate.op->compare_back ||
        gate.compact_label || gate.has_action() || gate.op->inline_guard) return {};
    const auto dst=op.ops[0].reg.value;
    if (full_register(dst)==ZYDIS_REGISTER_RSP) return {};
    const auto cmp=code.ops.find(gate.rva);
    if (cmp==code.ops.end() || cmp==code.ops.begin() || &std::prev(cmp)->second!=&op) return {};
    const auto &read=cmp->second;
    if (read.incoming || read.names || read.ins.operand_count_visible!=2 ||
        (read.ins.attributes&special_prefix)) return {};
    const auto comparison=read.ins.mnemonic;
    if (comparison!=ZYDIS_MNEMONIC_TEST && comparison!=ZYDIS_MNEMONIC_CMP && comparison!=ZYDIS_MNEMONIC_BT) return {};

    // Keep the load before any other memory access, and reject aliases
    // that would observe either the old or the new value depending on
    // operand evaluation order.
    const auto reg=compared_input(op,read);
    if (reg==ZYDIS_REGISTER_NONE) return {};
    auto assign="("+statement(image,input->rva,op,true)+")";
    if (reg!=dst && m!=ZYDIS_MNEMONIC_MOVZX) {
        // Equality on the low part of a sign extension can compare the
        // assigned value with the same sign-extended constant. A zero
        // test is unchanged by either kind of extension.
        const auto branch=gate.op->ins.mnemonic;
        const auto bits=op.ops[1].size;
        const bool equal=branch==ZYDIS_MNEMONIC_JZ;
        if (gate.op->comparisons==1 && (equal || branch==ZYDIS_MNEMONIC_JNZ)) {
            const auto &rhs=read.ops[1];
            const auto relation=equal==taken ? " == " : " != ";
            if (comparison==ZYDIS_MNEMONIC_CMP && rhs.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                const auto sign=std::uint64_t{1}<<(bits-1);
                const auto n=rhs.imm.value.u&(2*sign-1);
                return assign+relation+(n<sign ? integer(n) : "-"+integer(2*sign-n));
            }
            if (comparison==ZYDIS_MNEMONIC_TEST && rhs.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                read.ops[0].reg.value==reg && rhs.reg.value==reg)
                return equal==taken ? "!"+assign : assign;
        }
        if (gate.op->comparisons!=1 || (branch!=ZYDIS_MNEMONIC_JL && branch!=ZYDIS_MNEMONIC_JNL &&
            branch!=ZYDIS_MNEMONIC_JLE && branch!=ZYDIS_MNEMONIC_JNLE &&
            branch!=ZYDIS_MNEMONIC_JS && branch!=ZYDIS_MNEMONIC_JNS))
            assign="u"+std::to_string(bits)+"("+assign+")";
    }
    auto expr=render_condition(image,code,gate,true,{reg,assign},true);
    // Some flag predicates can simplify to constants or repeat one
    // operand. Neither transformation may drop or duplicate a write.
    const auto at=expr.find(assign);
    if (at==expr.npos || expr.find(assign,at+assign.size())!=expr.npos) return {};
    return expr;
}

// A scheduled if/else with one unlabelled copy per arm can carry
// a conditional expression. Preserve lazy loads. The destination is
// unconditionally written, even when it is also read by the predicate.
std::string register_choice(const Image &image,const FunctionCode &code,const BodyRow &head,
                            const BodyRow &left,const BodyRow &right,bool taken,const std::string *pair) {
    const auto single=[](const BodyRow &r) {
        return r.kind==BodyRowKind::Statement && r.op && r.region==RegionForm::None && r.count==1 &&
               r.compact_count==1 && !r.compact_exit() && !r.compact_label;
    };
    if (!single(left) || !single(right)) return {};
    const auto dst=choice_register(*left.op,*right.op);
    if (dst==ZYDIS_REGISTER_NONE) return {};
    const auto yes=choice_input(image,left.rva,*left.op,dst,true);
    const auto no=choice_input(image,right.rva,*right.op,dst,true);
    if (yes.empty() || no.empty()) return {};
    const bool binary=(yes=="1" && no=="0") || (yes=="0" && no=="1");
    if (binary && yes=="0") taken=!taken;
    auto test=pair ? pair[taken] : branch_expression(image,code,head,taken,nullptr);
    if (test.empty()) return {};
    // A deferred comparison may need to capture a memory load before
    // another transfer. Leave the raw flag test available to flag_span.
    if (!pair && head.kind==BodyRowKind::ShortAssembly) {
        const auto m=head.op->ins.mnemonic;
        const auto *raw=flags_test(taken ? m : opposite(m));
        if (raw && test==raw) return {};
    }
    auto text=reg(dst)+(binary ? "=bool("+test+")" : "=("+test+" ? "+yes+" : "+no+")");
    if (text.size()>128) return {};
    return text;
}

// Keep the actual transfer in the body. A jump to cold code, another
// window or a helper with private flag inputs is not a proven exit.
bool frame_tail(const Image &image,const FunctionCode &code,std::uint32_t ip,const FunctionOp &op) {
    const auto &ins=op.ins;
    if (image.sysv_abi() || image.project || !code.bound || code.inferred || op.linked() ||
        ins.mnemonic!=ZYDIS_MNEMONIC_JMP || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
        ins.operand_count_visible!=1 || (ins.attributes&ZYDIS_ATTRIB_HAS_BND)) return false;
    if (!op.direct) return ordinary_import_transfer(image,ip,ins,op.ops[0]);
    const auto target=*op.direct;
    if (target>=code.ops.begin()->first && target<*code.bound) return false;
    if (ordinary_import_thunk(image,target)) return true;
    const auto home=image.function_home(target);
    if (!home || home->first!=target || image.go_code(target)) return false;
    CallFlags flags{image,{}};
    const auto effect=flags.inspect(target,{},home->second);
    return !effect.read && (effect.overwritten&arithmetic_flags)==arithmetic_flags;
}

// For a second branch using the same flags, the first taken edge
// must not pass them on to any other observer.
bool flags_live_before(const FunctionOp &op) {
    const auto access=flag_access(op.ins,op.ops);
    return access.read || (op.live_flags_after & ~access.overwritten);
}

bool frame_flags_used(const Image &image,const FunctionCode &code,std::uint32_t ip,const FunctionOp &op) {
    if (!op.live_flags_after) return false;
    if (image.sysv_abi() || image.project || !code.bound || code.inferred) return true;
    auto it=std::next(code.ops.find(ip));
    std::uint64_t next=std::uint64_t(ip)+op.ins.length;
    if (it==code.ops.end() || it->first!=next) return true;
    if (op.ins.mnemonic==ZYDIS_MNEMONIC_SUB) {
        // A named Win64 import can obscure an otherwise dead allocation
        // flag. Still check the continuation for ADC, SETcc and friends.
        unsigned budget=20;
        return !image.has_imports() || !flags_escape(code,it,op.live_flags_after,budget,&image);
    }
    // ADD RSP followed by restores and a tail jump. frame_rows will
    // separately check the order, register identities and every join.
    for (unsigned n=0;n<=8 && it!=code.ops.end() && it->first==next;++n,++it) {
        const auto &[at,step]=*it;
        if (step.ins.mnemonic!=ZYDIS_MNEMONIC_POP) return !frame_tail(image,code,at,step);
        next+=step.ins.length;
    }
    return true;
}

// Queries on the seam of two rendering windows need the same local
// history as queries in the middle. Re-decode a bounded slice only for
// the single selected row. Never introduce foreign rows into either
// window's map or change the offsets used for pagination.
static std::unique_ptr<FunctionCode> call_neighbours(const Image &image,const FunctionCode &window,
    std::span<const FlowInstruction> ops,std::span<const std::uint32_t> labels,
    std::span<const std::uint32_t> incoming,std::size_t site,std::size_t width) {
    constexpr std::size_t before=16, after=10;
    const bool cross_left=site>=width && site%width<before;
    const bool cross_right=site%width+after>=width && site/width<(ops.size()-1)/width;
    if (!cross_left && !cross_right) return {};
    const auto call=ops[site].ip;
    const auto found=window.ops.find(call);
    if (found==window.ops.end() || found->second.linked() || found->second.ins.length!=5 ||
        window.automatic_types) return {};
    auto slice=std::make_unique<FunctionCode>(std::pmr::get_default_resource());
    slice->windowed=true;
    slice->window_incoming=window.window_incoming;
    slice->partial=window.partial;
    const auto first=site-std::min(site,before);
    auto label=std::lower_bound(labels.begin(),labels.end(),ops[first].ip);
    for (auto i=first;i<std::min(ops.size(),site+after+1);++i) {
        const auto &item=ops[i];
        auto &op=slice->ops.try_emplace(slice->ops.end(),item.ip)->second;
        if (!intel_decoder().read(image.at(item.ip,true),op.ins,op.ops) || op.ins.length!=item.length)
            return {};
        if (item.target!=UINT32_MAX) op.direct=item.target;
        while (label!=labels.end() && *label<item.ip) ++label;
        if (label!=labels.end() && *label==item.ip) op.incoming=incoming[label-labels.begin()];
        if (const auto ix=window.ops.find(item.ip);ix!=window.ops.end()) {
            op.incoming=std::max(op.incoming,ix->second.incoming);
            op.non_branch_entry=ix->second.non_branch_entry;
            op.indirect_entry=ix->second.indirect_entry;
            op.names=ix->second.names;
            op.remote_label=ix->second.remote_label;
        }
    }
    for (auto &[pc,op]:slice->ops)
        if (pc>call && op.ins.meta.category==ZYDIS_CATEGORY_COND_BR && op.direct)
            if (const auto dest=slice->ops.find(*op.direct);dest!=slice->ops.end()) op.destination=&dest->second;
    if (const auto known=window.known_calls.find(call);known!=window.known_calls.end())
        slice->known_calls.insert(*known);
    return slice;
}

NativeAnswer LargeBodyPages::page(const Image &image, FlowRange range, Offsets &state, const CallWindow &view,
                                  NativeMode mode,std::uint32_t limit,std::uint32_t skip,
                                  BodyFormat format,unsigned outline_count,bool local_writes,bool anchor_probe) {
    constexpr std::size_t width=4096;
    constexpr std::size_t window_limit=8;
    const auto &listing=view.listing;
    const std::span<const FlowInstruction> ops=listing.ops;
    const auto &switches=listing.switches;
    const auto &transfers=listing.transfers;
    const auto &labels=listing.labels;
    const auto &incoming=listing.incoming;
    const auto &partial=listing.partial;
    if (mode==NativeMode::Explain && !outline_count && ops.size()>=64)
        if (auto result=state.series.page(image,range,listing,limit,skip,format)) {
            if (!anchor_probe && skip && result->lines.empty()) {
                auto raw=page(image,range,state,view,NativeMode::Decompile,limit,skip,format,0,false,true);
                if (!raw.lines.empty()) {
                    raw.scope+="; compact rows exhausted, showing detail=full";
                    return raw;
                }
            }
            return std::move(*result);
        }
    auto &offsets=state.rows;
    if (offsets.empty()) offsets.push_back({0,0});
    const auto windows=(ops.size()+width-1)/width;
    const unsigned column=mode==NativeMode::Explain ? 0 : 1;
    const auto where=std::upper_bound(offsets.begin(),offsets.end(),skip,
        [&](auto requested,const auto &prefix){return requested<prefix[column];});
    auto n=static_cast<std::size_t>(where-offsets.begin()-1);
    // Reuse counted windows and walk any missing prefix just once. Only
    // the target window needs a row lookup. No intervening page is printed.
    auto target_window=windows;
    std::size_t site_index=0;
    if (format.call_site!=UINT32_MAX && limit && (mode==NativeMode::Explain || format.focus_source)) {
        const auto site=std::lower_bound(ops.begin(),ops.end(),format.call_site,
            [](const auto &op,auto ip){return op.ip<ip;});
        // An import has no direct branch target in the listing.
        // Use the same instruction and import checks as the ordinary body,
        // including when an explicit skip continues the requested page.
        if (site!=ops.end() && site->ip==format.call_site &&
            (format.focus_source ||
             ((!format.direct_ref_target || site->target==*format.direct_ref_target) &&
              listed_call(image,*site,format,range.end && partial.empty() ? &transfers : nullptr)))) {
            if (!skip) {
                site_index=static_cast<std::size_t>(site-ops.begin());
                target_window=site_index/width;
                n=std::min(target_window,offsets.size()-1);
            } else {
                // An explicit offset continues the same body, but the
                // selector must still name a reachable call instruction.
                format.call_site=UINT32_MAX;
                format.require_call=false;
            }
        } else if (format.require_call) return no_call_page();
        else format.call_site=UINT32_MAX;
    }
    // A wide switch can stop the ordinary first page before the first
    // table row. Only then do we need its actual length to align a seek.
    auto first_span=limit;
    if (target_window<windows && format.overview && std::any_of(switches.begin(),switches.end(),
        [](const auto &item){return item.second.case_pages.size()>=default_native_limit;})) {
        auto head=page(image,range,state,view,
                       mode,limit,0,{true,format.terse});
        if (!head.error.empty()) return head;
        first_span=head.preview_body_rows.value_or(limit);
    }
    NativeAnswer answer;
    answer.scope="pseudo-C";
    const auto requested=limit;
    if (!partial.empty()) answer.scope+="; partial: "+partial;
    bool inline_asm=false;
    for (; n<windows; ++n) {
        auto cached=std::find_if(recent.begin(),recent.end(),[&](const Window &w){return w.range==range && w.index==n;});
        if (cached!=recent.end() && format.maps_input() && !cached->function.body->track_sources) {
            cached->index=SIZE_MAX;
            cached=recent.end();
        }
        if (cached==recent.end()) {
            // Windows crossed solely to count rows reuse a single tail slot.
            cached=std::find_if(recent.begin(),recent.end(),[](const Window &w){return w.index==SIZE_MAX;});
            if (cached==recent.end()) {
                if (recent.size()<window_limit) recent.emplace_back();
                cached=std::prev(recent.end());
            }
            cached->index=SIZE_MAX;
            auto &window=cached->function;
            const auto part=ops.subspan(n*width,std::min(width,ops.size()-n*width));
            window.reset(part.front().ip);
            auto &code=*window.code;
            code.partial=partial;
            code.windowed=windows>1;
            code.has_targets=true;
            const auto end=part.back().ip;
            // Inspect only a short, verified prefix of remote branch targets.
            // A shared epilogue may discard every tested flag. Seed its live
            // inputs before the ordinary local backward propagation.
            CallFlags landings{image,{},static_cast<unsigned>(part.size())};
            for (const auto &item : part) {
                auto it=code.ops.try_emplace(code.ops.end(),item.ip);
                auto &op=it->second;
                if (!intel_decoder().read(image.at(item.ip,true),op.ins,op.ops) || op.ins.length!=item.length) {
                    answer.error="inconsistent instruction boundary at +0x"+hex_rva(item.ip);
                    return answer;
                }
                if (item.target!=UINT32_MAX) {
                    op.direct=item.target;
                    // Incomplete discovery can leave references to undecoded
                    // bytes. Only promise a label at an actual landing site.
                    if ((item.target<part.front().ip || item.target>end) &&
                        item.target>=ops.front().ip && item.target<=ops.back().ip &&
                        std::binary_search(labels.begin(),labels.end(),item.target)) {
                        const auto at=std::lower_bound(ops.begin(),ops.end(),item.target,
                            [](const auto &op,auto target){return op.ip<target;});
                        if (at!=ops.end() && at->ip==item.target) {
                            op.remote_label=true;
                            op.live_flags_after=arithmetic_flags;
                            if (item.flow!=Flow::Call && partial.empty()) {
                                const auto [slot,fresh]=landings.cache.try_emplace(item.target);
                                if (fresh) slot->second=landings.inspect(item.target,ops.subspan(at-ops.begin()));
                                op.live_flags_after=slot->second.read;
                            }
                        }
                    }
                }
                op.no_return=item.no_return;
            }
            for (auto it=switches.lower_bound(part.front().ip);it!=switches.end() && it->first<=end;++it)
                code.switches.insert(*it);
            for (auto it=transfers.lower_bound(part.front().ip);it!=transfers.end() && it->first<=end;++it)
                code.transfers.insert(*it);
            link_targets(code);
            // A branch in another window can enter the middle of a local
            // expression. Preserve its landing label and prohibit folding it.
            code.window_incoming=code.windowed && partial.empty() && !incoming.empty() &&
                incoming.size()==labels.size();
            if (!incoming.empty())
                for (auto it=std::lower_bound(labels.begin(),labels.end(),part.front().ip);it!=labels.end() && *it<=end;++it)
                    if (auto op=code.ops.find(*it);op!=code.ops.end())
                        op->second.incoming=std::max(op->second.incoming,incoming[it-labels.begin()]);
            const auto next=(n+1)*width;
            // Keep partial owner graphs available to the stack-specific
            // proof. Other call analyses still require window_incoming.
            const bool full=range.end && !image.sysv_abi() && !listing.overlapping &&
                !listing.resume && listing.call_entries.empty() &&
                ((code.window_incoming && !listing.switch_limited) ||
                 (code.windowed && !partial.empty() && labels.size()==incoming.size()));
            window.body.emplace(plan_body(image,code,range.start,false,
                next<ops.size() ? std::optional{ops[next].ip} : std::nullopt,full ? &view : nullptr));
            CallFlags proof{image,{}};
            window.body->track_sources=format.maps_input();
            compact_labels(image,code,*window.body,proof);
            if (!image.go_code(range.start)) compact_first_uses(image,code,*window.body,proof,ops);
        }
        auto &window=cached->function;
        auto &body=*window.body;
        if (n+1==offsets.size())
            offsets.push_back({offsets[n][0]+body.view_size(true),offsets[n][1]+body.view_size(false)});
        const auto begin=offsets[n][column],end=offsets[n+1][column];
        if (target_window<windows) {
            if (n<target_window) continue;
            cached->range=range;
            cached->index=n;
            recent.splice(recent.begin(),recent,cached);
            // Keep the selector through one-row rendering. Translate the
            // local position back to the whole body exactly once for next.
            const bool single=format.require_call && limit==1 && !outline_count && !format.overview &&
                !image.project && !image.sysv_abi() && range.end && window.code->windowed;
            if (single && (window.code->window_incoming || local_writes)) {
                if (local_writes) body.call_exits=true;
                auto local=call_neighbours(image,*window.code,ops,labels,incoming,site_index,width);
                auto scope=partial.empty() ? std::string{} : "; partial: "+partial;
                auto result=body_page(image,*window.code,body,std::move(scope),mode,1,0,format,false,0,local.get());
                if (!result.error.empty()) return result;
                if (begin) result.selected_page_skip=static_cast<std::uint32_t>(begin+result.selected_page_skip.value_or(0));
                result.limited|=n+1<windows;
                return result;
            }
            const auto row=direct_call_row(image,*window.code,body,format,mode);
            if (!row && format.require_call) return no_call_page();
            // An unresolved transfer outside this window may skip a
            // setter. Keep the ordinary page and its partial scope.
            // Only quote local writes before a directly selected row.
            std::string path;
            if (single && row && !partial.empty() && !incoming.empty() && incoming.size()==labels.size()) {
                const auto &item=body.view_at(true,*row);
                if (!item.has_action() && !item.projected_calls && item.op==&window.code->ops.at(format.call_site)) {
                    auto local=call_neighbours(image,*window.code,ops,labels,incoming,site_index,width);
                    FocusedCall focus;
                    path=focused_call_literals(image,local ? *local : *window.code,body,format.call_site,item.rva,focus);
                }
            }
            format.call_site=UINT32_MAX;
            format.require_call=false;
            format.focus_source=false;
            // Continue with normal whole-body pagination, including pages
            // that straddle a window boundary. A missing row opens the entry.
            const auto stride=limit+outline_count;
            const bool seek=row && begin+*row>=first_span;
            if (seek) {
                skip=static_cast<std::uint32_t>(first_span+((begin+*row-first_span)/stride)*stride);
                limit=stride;
                format.overview=false;
            }
            auto result=page(image,range,state,view,mode,limit,skip,format);
            if (!path.empty() && result.lines.size()==1) result.lines.front().text+=path;
            if (seek) result.selected_page_skip=skip;
            return result;
        }
        if (skip>=end) continue;
        cached->range=range;
        cached->index=n;
        recent.splice(recent.begin(),recent,cached);
        const auto local=skip>begin ? skip-begin : 0;
        const auto count=std::min<std::size_t>(limit,end-begin-local);
        auto slice=body_page(image,*window.code,body,{},mode,count,local,format);
        inline_asm|=body.uses_assembly(mode==NativeMode::Explain);
        for (auto &line:slice.lines) answer.lines.push_back(std::move(line));
        for (auto &group:slice.sources) answer.sources.push_back(std::move(group));
        answer.src_truncated|=slice.src_truncated;
        if (slice.preview_body_rows) {
            answer.preview_body_rows=requested-limit+*slice.preview_body_rows;
            answer.limited=true;
            break;
        }
        limit-=static_cast<std::uint32_t>(count);
        if (!limit) {
            answer.limited=begin+local+count<end || n+1<windows;
            break;
        }
    }
    if (inline_asm) answer.scope+="; inline assembly";
    // Skip and next count the actual rows of each view. A compact
    // expression can consume many decompile rows, including reordered
    // branches. At an otherwise silent cross-view overshoot return a
    // concrete instruction anchor without silently changing the query.
    if (!anchor_probe && skip && answer.lines.empty() && !format.require_call &&
        offsets.size()==windows+1 &&
        skip>=offsets.back()[column] && skip<offsets.back()[1-column]) {
        const auto other=column ? NativeMode::Explain : NativeMode::Decompile;
        auto matching=page(image,range,state,view,other,requested,skip,format,0,false,true);
        if (!matching.lines.empty()) {
            if (mode==NativeMode::Explain) {
                matching.scope+="; compact rows exhausted, showing detail=full";
                return matching;
            }
            answer.scope+="; explain row at --from=0x"+hex_rva(matching.lines.front().rva);
        }
    }
    return answer;
}

std::string ordered_float_condition(const FunctionOp &select,const std::string &a,const std::string &b) {
    return render_float_outcomes(float_outcomes(flag_select(select)),a,b);
}

std::string float_branch_condition(const Image &image,std::uint32_t ip,ZydisMnemonic branch,const FloatOperands &values,
                                   std::optional<bool> selected) {
    FunctionOp op;
    auto outcomes=float_outcomes(branch);
    if (!outcomes || !intel_decoder().read(image.at(ip,true),op.ins,op.ops) ||
        !scalar_compare_width(op.ins.mnemonic)) return {};
    if (selected) {
        if (op.ins.avx.has_sae || op.ins.operand_count_visible!=2 ||
            op.ins.attributes&(special_prefix|ZYDIS_ATTRIB_HAS_SEGMENT) || op.ins.address_width!=64) return {};
        // Complement the hardware outcomes, including unordered. In
        // particular !JB is >=, while JB itself also accepts a NaN.
        if (!*selected) outcomes^=15u;
    }
    return float_condition(image,ip,op,outcomes,0,values);
}

// A physical write on a point query. Name just the low part for
// scalar moves, without assigning a source-level type to the slot.
std::string focused_vector_write(const Image &image,std::uint32_t ip,const FunctionOp &op) {
    const auto &ins=op.ins;
    if (op.names || ins.operand_count_visible<2 || !xmm_operand(op.ops[0]) ||
        (ins.attributes&special_prefix) || (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
          ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_VEX)) return {};
    const auto dst=reg(op.ops[0].reg.value);
    const auto &src=op.ops[ins.operand_count_visible-1];
    if (xmm_full_copy(ins)) {
        if (ins.operand_count_visible!=2 || !xmm_operand(src) || src.reg.value==op.ops[0].reg.value) return {};
        return dst+"="+reg(src.reg.value);
    }
    const auto bits=xmm_scalar_result_bits(ins);
    const auto need=bits==32 ? 1u : 3u;
    const bool raw=ins.mnemonic==ZYDIS_MNEMONIC_MOVD || ins.mnemonic==ZYDIS_MNEMONIC_VMOVD ||
                   ins.mnemonic==ZYDIS_MNEMONIC_MOVQ || ins.mnemonic==ZYDIS_MNEMONIC_VMOVQ;
    if (!bits || !xmm_argument_write(ins,xmm_write(ins,op.ops,need),bits,!raw)) return {};
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_MOVD: case ZYDIS_MNEMONIC_VMOVD:
    case ZYDIS_MNEMONIC_MOVQ: case ZYDIS_MNEMONIC_VMOVQ:
    case ZYDIS_MNEMONIC_MOVSS: case ZYDIS_MNEMONIC_MOVSD:
    case ZYDIS_MNEMONIC_VMOVSS: case ZYDIS_MNEMONIC_VMOVSD: {
        const auto lane=".lo"+std::to_string(bits);
        if (xmm_operand(src)) {
            if (src.reg.value==op.ops[0].reg.value) return {};
            return dst+lane+"="+reg(src.reg.value)+lane;
        }
        if (src.size!=bits || (src.type!=ZYDIS_OPERAND_TYPE_MEMORY &&
            (!raw || src.type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr_number(src.reg.value)<0))) return {};
        const auto rhs=value(image,ip,op,src,bits);
        return rhs.empty() ? std::string{} : dst+lane+"="+rhs;
    }
    default:
        // Keep exact arithmetic, conversion and rounding semantics.
        return instruction_text(intel_decoder().formatter,image,ip,op,true);
    }
}

std::string format_flow_instruction(const Image &image, std::uint32_t rva, unsigned length,
                                    std::optional<std::uint32_t> direct) {
    FunctionOp op{};
    op.direct = direct;
    const auto &decoder = intel_decoder();
    const auto bytes = image.at(rva, true);
    if (bytes.size()<length) return "(unformatted instruction)";
    if (!decoder.read(bytes.first(length),op.ins,op.ops)) {
        std::string line;
        if (length && decode_apx(bytes.first(length),image.pe.image_base+rva,&line).length==length)
            return line;
        return "(unformatted instruction)";
    }
    if (op.ins.length != length)
        return "(unformatted instruction)";
    if (!op.direct && (op.ins.meta.category==ZYDIS_CATEGORY_CALL || op.ins.meta.category==ZYDIS_CATEGORY_COND_BR ||
        op.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) && op.ins.raw.imm[0].is_relative) {
        const auto target=std::int64_t(rva)+length+op.ins.raw.imm[0].value.s;
        if (target>=0 && target<image.pe.image_size) op.direct=static_cast<std::uint32_t>(target);
    }
    return instruction_text(decoder.formatter, image, rva, op);
}

namespace {
// Direct queries and a bounded, single-hop delegate need the same local
// targets. Never infer a field from a jump table before checking coverage.
void finish_transfers(const Image &image,std::uint32_t start,FunctionCode &code,bool replayed=false) {
    const bool discovered=code.partial.empty();
    const bool clean=(discovered || code.switch_limited) && !code.overlap && !code.fragment;
    if (!replayed && !code.switches.empty()) {
        for (const auto &[ip,op] : code.ops)
            if (op.direct) note_switch_entry(code.switches,*op.direct);
        for (const auto &[ip,table] : code.switches) {
            table.each_transfer([&](auto target,unsigned){note_switch_entry(code.switches,target);});
            for (auto target:table.other_local) note_switch_entry(code.switches,target);
        }
        for (const auto &[ip,targets]:code.jumps)
            for (auto target:targets) note_switch_entry(code.switches,target);
        // A partial selector domain can still have a complete set of
        // local successors. Only use this fact for field propagation.
        code.switch_limited=switch_coverage(image,code.switches,code.partial,
            code.ops.contains(start) ? start : code.ops.begin()->first,code.ops.rbegin()->first) && image.is_elf();
    }
    link_targets(code);
    if (!replayed && code.bound && image.is_elf()) mark_closed_joins(image,start,code,discovered);
    if (!code.switches.empty()) {
        std::uint32_t low=UINT32_MAX;
        for (auto it=code.switches.rbegin();it!=code.switches.rend();++it) {
            low=std::min(low,it->second.proof_start);
            it->second.suffix_start=low;
        }
        code.switch_edges_closed=clean &&
            std::all_of(code.switches.begin(),code.switches.end(),[&](const auto &item) {
                const auto &table=item.second;
                return !table.possible() || (table.checked_local_domain() &&
                    std::all_of(table.other_local.begin(),table.other_local.end(),[&](auto ip){return code.ops.contains(ip);}));
            });
    }
}

// A missing successor can change a join anywhere in the helper. Keep
// only the straight-line operations executed on first entry, before a
// call or branch. The caller still reports why the rest was omitted.
bool retain_entry_prefix(std::uint32_t entry,FunctionCode &code) {
    auto next=entry;
    auto stop=code.ops.begin();
    for (;stop!=code.ops.end();++stop) {
        const auto &[ip,op]=*stop;
        const auto kind=op.ins.meta.category;
        if (ip!=next || kind==ZYDIS_CATEGORY_CALL || kind==ZYDIS_CATEGORY_INTERRUPT ||
            kind==ZYDIS_CATEGORY_SYSCALL || kind==ZYDIS_CATEGORY_SYSTEM ||
            kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR || terminal(op)) break;
        next+=op.ins.length;
    }
    if (stop==code.ops.begin()) return false;
    code.cfg.reset();
    code.ops.erase(stop,code.ops.end());
    code.switches.clear();
    code.jumps.clear();
    code.has_targets=code.back_edge=false;
    return true;
}

void attach_exception_graph(FunctionCode &code,std::optional<std::uint32_t> end,
                            const ExceptionPaths *exception_paths) {
    if (!code.cfg_eh && exception_paths && !code.fragment && !code.inferred &&
        !code.windowed && !code.overlap && code.bound==end) {
        code.cfg_eh=exception_paths->graph_edges();
        if (code.cfg_eh) code.cfg.reset();
    }
}

// Walk at most one direct hop for wrappers, a single loaded object or
// an explicit copy on one side of the first branch.
// A callee row stays anchored to the actual access.
// The transfer site is separate, so it cannot be mistaken for a local load.
void forwarded_fields(const Image &image,const Project &types,FunctionCode &parent,FieldCache *cache=nullptr) {
    auto &out=*parent.observations;
    auto calls=std::move(parent.field_calls);
    parent.field_calls.clear();
    // Spend the callee budget on the primary body before earlier ELF partitions.
    const auto earlier=[elf=image.is_elf()](const auto &a,const auto &b) {
        return std::pair{elf && a.ip<a.caller,a.ip}<std::pair{elf && b.ip<b.caller,b.ip};
    };
    // Reserve one ordinary walk for each of the original eight
    // transfers. A large dispatch can consume more than before, but
    // cannot displace an already reachable small helper later on.
    // Extra stack transfers may use the remaining budget only after
    // the original register transfers, including the unreserved tail.
    const auto extra=std::ranges::find(calls,true,&FieldCall::additional);
    const unsigned protected_count=image.sysv_abi() ? 0u : std::min<unsigned>(8,static_cast<unsigned>(extra-calls.begin()));
    const auto split=calls.begin()+protected_count;
    std::sort(calls.begin(),split,earlier);
    std::sort(split,extra,earlier);
    std::sort(extra,calls.end(),earlier);
    unsigned ordinary_budget=1024,budget=image.sysv_abi() ? ordinary_budget : 4096u;
    struct Group { std::size_t first,ordinary_end; std::uint32_t site,target; unsigned sites; };
    std::vector<Group> groups;
    std::string incomplete;
    ExceptionCache children(image);
    std::pmr::unsynchronized_pool_resource storage;
    for (unsigned i=0;i<calls.size();++i) {
        const auto &call=calls[i];
        if (!budget) { parent.field_limit=true; break; }
        if (image.at(call.target,true).empty() || parent.ops.contains(call.target) ||
            (parent.bound && call.target>=call.caller && call.target<*parent.bound)) continue;
        auto next=parent.ops.lower_bound(call.target);
        if (next!=parent.ops.begin()) {
            const auto &[ip,op]=*std::prev(next);
            if (std::uint64_t(ip)+op.ins.length>call.target) continue;
        }
        std::optional<std::uint32_t> end;
        if (call.depth && image.has_entry() && call.target==image.pe.entry_rva) continue;
        bool bounded_pe=false;
        const auto piece=image.runtime_piece(call.target);
        if (piece) {
            const auto begin=call.depth ? piece->entry : piece->begin;
            end=call.depth ? piece->entry_end : piece->end;
            if (begin!=call.target || *end<=call.target) continue;
            bounded_pe=piece->win64_unwind && piece->entry==call.target &&
                       image.contiguous_code(call.target,*end-call.target);
        } else if (call.depth) continue;
        else if (parent.ops.at(call.ip).ins.meta.branch_type==ZYDIS_BRANCH_TYPE_SHORT) {
            // A short jump over padding may still be inside the caller.
            const auto &entries=image.executable_exports();
            if (!std::binary_search(entries.begin(),entries.end(),call.target)) continue;
        }
        const unsigned reserve=i+1<protected_count ? 384u*(protected_count-i-1) : 0u;
        const auto available=budget-reserve;
        const auto allowance=bounded_pe ? available : std::min({available,ordinary_budget,384u});
        if (!allowance) { parent.field_limit=true; continue; }
        // Only untyped, non-nested calls share field names. Discovery
        // itself depends on the target, not on which input is forwarded.
        auto *memo=cache && bounded_pe && !call.depth ? &cache->at(call.target) : nullptr;
        if (memo && memo->target==call.target && memo->visited) {
            if (memo->visited>allowance || (memo->limited && memo->visited==allowance)) {
                parent.field_limit=true;
                budget-=allowance;
                continue;
            }
            if (!memo->limited && memo->inputs==call.inputs && memo->stack==call.stack) {
                budget-=memo->visited;
                if (!memo->rows.empty()) {
                    groups.push_back({out.size(),out.size()+memo->ordinary,call.ip,call.target,call.sites});
                    out.insert(out.end(),memo->rows.begin(),memo->rows.end());
                }
                continue;
            }
        }
        FunctionCode code(&storage);
        // ELF split targets share the ordinary pool, except for a
        // single bounded callee which gets a normal function walk.
        const bool single=end && image.is_elf() && calls.size()==1;
        WalkEnd status;
        if (single) status=discover(image,call.target,end,true,code,true,4096,0,TransferView::Edges);
        else {
            status=discover(image,call.target,end,true,code,bounded_pe,allowance,image.is_elf() ? budget-allowance : 0,
                            TransferView::Edges);
            const auto used=static_cast<unsigned>(code.ops.size());
            budget-=used;
            if (!bounded_pe) ordinary_budget-=used;
            if (memo && status==WalkEnd::Budget) *memo={call.target,used,true,{},{}};
        }
        const bool stops=bounded_pe && !call.depth && status==WalkEnd::Stopped &&
                         code.jumps.empty() && code.switches.empty();
        if (!code.ops.empty() && !code.overlap && (code.partial.empty() || stops))
            finish_transfers(image,call.target,code);
        if (code.ops.empty() || code.overlap || !code.partial.empty()) {
            if (status==WalkEnd::Budget && !call.depth) parent.field_limit=true;
            else if (single && !call.depth && out.empty() && !code.partial.empty())
                parent.field_scope="no confirmed argument fields; partial: callee "+code.partial;
            else if (bounded_pe && !call.depth && incomplete.empty()) {
                incomplete="; partial: callee +0x"+hex_rva(call.target)+" ";
                incomplete+=!code.partial.empty() ? code.partial :
                    (code.overlap ? "overlap" : "no decoded instructions");
            }
            if (!bounded_pe || call.depth || code.ops.empty() || code.overlap || status==WalkEnd::Budget)
                continue;
            if (!stops && !code.switch_edges_closed && !retain_entry_prefix(call.target,code)) continue;
            // A truncated answer must not satisfy a later complete walk.
            memo=nullptr;
        }
        if (piece && primary_range(*piece,call.target,end) && exception_key(image,*piece))
            attach_exception_graph(code,end,&children.get(*piece));
        const auto ordinary=types.bind(image,call.target,code,&call);
        auto &rows=*code.observations;
        if (memo && rows.size()<=24) {
            std::size_t bytes=0;
            for (const auto &row:rows) bytes+=row.text.size();
            if (bytes<=2048)
                *memo={call.target,static_cast<unsigned>(code.ops.size()),false,call.inputs,rows,ordinary,call.stack};
        }
        if (rows.empty()) continue;
        groups.push_back({out.size(),out.size()+ordinary,call.ip,call.target,call.sites});
        out.insert(out.end(),std::make_move_iterator(rows.begin()),std::make_move_iterator(rows.end()));
    }
    if (groups.empty()) {
        if (!incomplete.empty()) {
            if (parent.field_scope.empty())
                parent.field_scope=out.empty() ? "no confirmed argument fields" : "observed field accesses";
            parent.field_scope+=incomplete;
        }
        return;
    }
    const auto first=groups.front().first;
    for (auto &line:std::span(out).subspan(first)) line.forwarded=true;
    if (first) {
        if (parent.field_scope.empty()) parent.field_scope="observed field accesses";
        parent.field_scope+="; ";
    } else parent.field_scope.clear();
    parent.field_scope+="possible callee accesses";
    if (groups.size()==1) {
        const auto &g=groups.front();
        auto name=image.display_name(g.target);
        if (name.empty()) name="+0x"+hex_rva(g.target);
        parent.field_scope+=" via "+name+" at +0x"+hex_rva(g.site);
        if (g.sites>1) parent.field_scope+=" x"+std::to_string(g.sites);
        if (g.first || !image.legacy_text) {
            const auto via=" via +0x"+hex_rva(g.site);
            for (auto &line:std::span(out).subspan(g.first)) line.text+=via;
        }
    } else {
        // Repeated calls often touch exactly the same header fields. Preserve
        // the first access and transfer, and count distinct contributing sites.
        struct Sites { std::uint32_t first=0,last=0,count=0; bool conditional=false; };
        std::vector<Sites> sites(out.size());
        {
            std::map<std::string_view,std::size_t> seen;
            std::size_t group=0;
            for (std::size_t i=first;i<out.size();++i) {
                if (group+1<groups.size() && groups[group+1].first==i) ++group;
                const auto site=groups[group].site;
                auto [it,fresh]=seen.try_emplace(out[i].text,i);
                auto &item=sites[it->second];
                // Two distinct instructions in one helper can use the
                // same printed index register with different values.
                // Adding a second helper must not hide either access.
                if (!fresh && item.last==site && out[it->second].rva!=out[i].rva) {
                    sites[i]={site,site,groups[group].sites,i>=groups[group].ordinary_end};
                    continue;
                }
                if (fresh) {
                    item.first=site;
                    item.conditional=i>=groups[group].ordinary_end;
                }
                if (fresh || item.last!=site) item.count+=groups[group].sites;
                item.last=site;
            }
        }
        // Keep ordinary accesses from later helpers on the first page
        // ahead of conditional evidence from an earlier helper.
        std::vector<NativeLine> later;
        std::size_t n=first;
        for (std::size_t i=first;i<out.size();++i) if (sites[i].count) {
            auto &row=out[i];
            row.text+=" via +0x"+hex_rva(sites[i].first);
            if (sites[i].count>1) row.text+=" x"+std::to_string(sites[i].count);
            if (sites[i].conditional) later.push_back(std::move(row));
            else {
                if (n!=i) out[n]=std::move(row);
                ++n;
            }
        }
        out.resize(n);
        out.insert(out.end(),std::make_move_iterator(later.begin()),std::make_move_iterator(later.end()));
    }
    parent.field_scope+=incomplete;
    Project::compact_unions(out);
}

// A scalar CALL row has its own instruction address until rows are grouped.
// Argument projection may have rewritten the label as if it were a caller
// operand. Use the decoded target and explicit project for that token alone;
// don't touch the cached expressions, ABI evidence or argument list.
bool append_scalar_call(std::string &out,const Project &project,std::uint32_t entry,const FunctionCode &code,
                        std::span<const NativeLine> rows,const NativeLine &row) {
    std::string_view rhs=row.text;
    const bool binding=rhs.starts_with('v');
    if (binding) {
        if (rhs.size()<2 || rhs[1]<'1' || rhs[1]>'9') return false;
        const auto end=rhs.find_first_not_of("0123456789",1);
        if (end==rhs.npos || !rhs.substr(end).starts_with(" = ")) return false;
        rhs.remove_prefix(end+3);
    }
    // Only an independent call or a single SSA binding, not an expression.
    const auto close=binding ? ").rax" : ")";
    if (!rhs.starts_with("call(+0x") || !rhs.ends_with(close) || rhs.find("call(",1)!=rhs.npos ||
        code.fragment || code.overlap || !code.partial.empty()) return false;
    const auto it=code.ops.find(row.rva);
    if (it==code.ops.end()) return false;
    const auto &op=it->second;
    if (!op.direct || op.linked() || op.no_return || op.ins.mnemonic!=ZYDIS_MNEMONIC_CALL ||
        op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || !op.ins.raw.imm[0].is_relative ||
        op.ins.operand_count_visible!=1 || op.ops[0].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return false;
    const auto name=project.label(*op.direct);
    if (!name.starts_with("arg") || name.size()<4 || name[3]<'1' || name[3]>'9') return false;
    unsigned slot;
    const auto last=name.data()+name.size();
    const auto [end,ec]=std::from_chars(name.data()+3,last,slot);
    if (ec!=std::errc{} || end!=last || project.resolve(name)!=op.direct) return false;
    const auto input=project.parameter(entry,slot-1);
    if (input.name.empty() || input.reference || input.name==name) return false;
    const auto head="call(+0x"+hex_rva(*op.direct)+" ";
    if (!rhs.starts_with(head)) return false;
    rhs.remove_prefix(head.size());
    if (!rhs.starts_with(input.name)) return false;
    const auto offset=row.text.size()-rhs.size();
    rhs.remove_prefix(input.name.size());
    if ((!rhs.starts_with(", ") && rhs!=close) ||
        std::count_if(rows.begin(),rows.end(),[&](const auto &r){return r.rva==row.rva;})!=1) return false;
    out.append(row.text,0,offset);
    out+=name;
    out+=rhs;
    return true;
}
} // namespace

// A cleanup entry must be separate from every decoded normal instruction,
// including the interior of an instruction. Reject resumable paths and
// unrecognized handler layouts, even if their unwind offsets look familiar.
static bool separate_cleanup(const FunctionCode &code,const ExceptionPaths &paths) {
    if (!paths.cleanup_only || paths.paths.empty() || (!paths.msvc_roots && !paths.gnu_roots)) return false;
    for (const auto &path:paths.paths) {
        if (!path.entry || !path.continuations.empty() || path.filter) return false;
        const auto next=code.ops.upper_bound(path.entry);
        if (next==code.ops.begin()) continue;
        const auto &[ip,op]=*std::prev(next);
        if (path.entry-ip<op.ins.length) return false;
    }
    return true;
}

// Multiple protected ranges can share a pad or converge on a single
// destructor loop. Decode their union once, in a fresh data-flow context.
// Report physical call sites only. The listing does not assert an execution
// order or that all of the calls run when any one operation throws.
template<class Visit>
static bool walk_unwind_calls(const Image &image,std::uint32_t begin,std::uint32_t end,CFGProtectedCalls &pads,
                              FunctionCode &cleanup,bool operands,unsigned budget,Visit visit) {
    const auto normal=pads.normal;
    if (normal.empty() || !std::ranges::binary_search(normal,begin,{},&FlowInstruction::ip)) return false;
    FunctionRegions frames{image,{begin,end},true};
    for (auto i:{normal.front(),normal.back()}) {
        const auto span=frames.locate(i.ip,true);
        if (!span.second || i.length>span.second-i.ip) return false;
    }
    if (!pads.seed([&](const CFGExceptionEdges::Edge &edge) {
        const auto span=frames.locate(edge.begin,true);
        return span.second && edge.target>=span.first && edge.target<span.second && edge.end<=span.second;
    })) return false;
    const auto &roots=pads.roots;
    if (roots.empty()) return true;
    cleanup.fragment=true;
    // The parser already bounds the number of LSDA records. A hundred
    // records can share just one pad. Charge unique decoded instructions,
    // keeping the original short budget for the automatic supplement.
    const auto cold=budget>=4096 && !image.symbols ? split_landing_budget : 0u;
    const auto status=discover(image,begin,end,operands,cleanup,false,budget,cold,TransferView::Edges,&pads);
    if (status!=WalkEnd::Complete || cleanup.overlap || !cleanup.partial.empty()) return false;
    // Landing pads are independent roots, not calls into the middle of
    // an instruction stream. They have no pre-existing outgoing setup.
    for (auto root:roots) if (!cleanup.ops.contains(root) && !pads.rejoined(root)) return false;
    if (operands) link_targets(cleanup);
    auto next=normal.begin();
    for (const auto &[ip,insn]:cleanup.ops) {
        // Cold normal blocks and pads can be interleaved. A catch may
        // rejoin a normal block. Do not report shared calls twice, and
        // reject any disagreement about instruction boundaries.
        while (next!=normal.end() && next->ip+next->length<=ip) ++next;
        if (next!=normal.end() && next->ip<ip+insn.ins.length) {
            if (next->ip!=ip || next->length!=insn.ins.length) return false;
            continue;
        }
        if (insn.ins.meta.category==ZYDIS_CATEGORY_CALL) visit(ip,insn);
    }
    return true;
}

// calls and calls direct: need physical transfers, not signatures or
// argument setup. Never append these independent entries to the normal
// graph used by guards, callbacks, assembly or a replayed function body.
std::optional<std::vector<FlowInstruction>> unwind_call_sites(const Image &image,const FlowListing &code,
                                                              FlowRange range,const ExceptionPaths &paths,bool &partial) {
    if (!range.end || code.ops.empty() || code.overlapping || code.resume || !paths.gnu_roots) return std::nullopt;
    std::pmr::monotonic_buffer_resource storage;
    FunctionCode cleanup(&storage);
    CFGProtectedCalls pads(paths,code.ops,code.partial.empty());
    std::vector<FlowInstruction> sites;
    if (!walk_unwind_calls(image,range.start,*range.end,pads,cleanup,false,4096,[&](auto ip,const FunctionOp &op) {
        sites.push_back(op.as_flow(ip,image.pe.subsystem));
    })) return std::nullopt;
    partial|=pads.partial;
    return sites;
}

// Exceptional entries don't inherit the ordinary caller's register state.
// Quote a value only when the callee reads that location and its last
// definition survives to the CALL. Keep partial layouts in physical order
// with register names, even if RCX and RDX are both present.
namespace {
struct UnwindInputs {
    using Values=std::array<std::string,EntryReads::unix_regs.size()>;
    using Edge=std::pair<std::uint32_t,std::uint32_t>;
    const Image &image;
    const FunctionCode &code;
    bool local;
    // Use the same physical ABI as the entry-read proof. No slot or
    // caller value is implied simply by reaching a landing pad.
    std::span<const unsigned> slots() const {
        return image.sysv_abi() ? std::span<const unsigned>(EntryReads::unix_regs)
                                : std::span<const unsigned>(EntryReads::win);
    }
    std::vector<std::uint32_t> entries;
    std::optional<std::vector<Edge>> branches;

    std::uint32_t entry(std::uint32_t pc) const {
        const auto bound=std::upper_bound(entries.begin(),entries.end(),pc);
        return bound==entries.begin() ? 0 : *std::prev(bound);
    }
    Values before(std::uint32_t pc,std::uint32_t stop,unsigned wanted) const;
    bool collect(std::uint32_t pc,std::uint32_t landing,FunctionCode::KnownCall &site,Values &inputs);
};

UnwindInputs::Values UnwindInputs::before(std::uint32_t pc,std::uint32_t stop,unsigned wanted) const {
    Values inputs;
    unsigned changed=0;
    bool stored=false;
    auto it=code.ops.find(pc);
    for (unsigned steps=0;wanted && steps<(local ? 8u : 1u) && it!=code.ops.begin();++steps) {
        const auto &[next,op]=*it;
        // collect() has already accounted for all edges into the CALL.
        if ((op.incoming && (steps || op.ins.mnemonic!=ZYDIS_MNEMONIC_CALL)) ||
            op.remote_label || op.non_branch_entry || next<=stop) break;
        const auto &[ip,move]=*--it;
        const auto &ins=move.ins;
        if (ip<stop || ip+ins.length!=next) break;
        if (ins.mnemonic==ZYDIS_MNEMONIC_VZEROUPPER) continue;
        if (ins.address_width!=64 || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
            (ins.attributes&(special_prefix|ZYDIS_ATTRIB_HAS_SEGMENT))) break;
        // The fall-through of a null check can still have one predecessor.
        if ((move.direct && flags_test(ins.mnemonic)) || ins.mnemonic==ZYDIS_MNEMONIC_TEST ||
            ins.mnemonic==ZYDIS_MNEMONIC_CMP || ins.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
        const bool address=ins.mnemonic==ZYDIS_MNEMONIC_LEA;
        const bool copy=ins.mnemonic==ZYDIS_MNEMONIC_MOV;
        if (ins.operand_count_visible!=2) break;
        const auto &dst=move.ops[0],&source=move.ops[1];
        if (!address && !copy && !((ins.mnemonic==ZYDIS_MNEMONIC_ADD || ins.mnemonic==ZYDIS_MNEMONIC_SUB) &&
            dst.type==ZYDIS_OPERAND_TYPE_REGISTER && source.type==ZYDIS_OPERAND_TYPE_IMMEDIATE)) break;
        if (dst.type==ZYDIS_OPERAND_TYPE_MEMORY) {
            // Even a store through a different base can alias a prior
            // load. It need not invalidate an address made with LEA.
            stored=true;
            continue;
        }
        const int id=dst.type==ZYDIS_OPERAND_TYPE_REGISTER ? gpr_number(dst.reg.value) : -1;
        if (id<0 || id==4) break;
        changed|=1u<<id; // Includes partial writes and self-dependent definitions.
        const auto live=[&](ZydisRegister r) {
            const int n=gpr_number(r);
            return n>=0 && !(changed&(1u<<n));
        };
        const auto args=slots();
        for (unsigned i=0;i<args.size();++i) {
            const auto bit=1u<<i;
            if (!(wanted&bit) || unsigned(id)!=args[i]) continue;
            wanted&=~bit;
            if (dst.size!=64 || (!address && !copy)) break;
            std::string value;
            if (copy && source.type==ZYDIS_OPERAND_TYPE_REGISTER && source.size==64 &&
                gpr_number(source.reg.value)>=0 && source.reg.value!=dst.reg.value) {
                value=reg(source.reg.value);
                // A loop can advance the iterator between MOV and CALL.
                // Name the value at the copy, never the updated register.
                if (!live(source.reg.value)) value+="@+0x"+hex_rva(ip);
            }
            if (source.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                const auto &mem=source.mem;
                if (address && (mem.base==ZYDIS_REGISTER_RIP || mem.base==ZYDIS_REGISTER_NONE || live(mem.base)) &&
                    (mem.index==ZYDIS_REGISTER_NONE || live(mem.index)))
                    value=location(image,ip,move,source,false);
                if (copy && !stored && source.size==64 && live(mem.base) && mem.index==ZYDIS_REGISTER_NONE &&
                    (local || mem.base==ZYDIS_REGISTER_RSP))
                    value="["+location(image,ip,move,source,false)+"]";
            }
            inputs[i]=std::move(value);
            break;
        }
    }
    return inputs;
}

bool UnwindInputs::collect(std::uint32_t pc,std::uint32_t landing,FunctionCode::KnownCall &site,Values &inputs) {
    const auto args=slots();
    unsigned wanted=site.inputs&site.wide&~site.vectors&((1u<<args.size())-1);
    if (site.literals) wanted&=~site.literals->mask;
    if (!wanted || (!local && site.count!=1) || !landing || pc==landing) return false;
    const auto at=code.ops.find(pc);
    const auto &call=at->second;
    if (call.remote_label || call.non_branch_entry || call.incoming>2) return false;
    if (!call.incoming) inputs=before(pc,landing,wanted);
    else {
        // Build the reverse index at most once, only for a branch into
        // a selected CALL. A noreturn instruction cannot fall through.
        if (!local) return false;
        if (!branches) {
            auto &edges=branches.emplace();
            for (const auto &[ip,op]:code.ops)
                if (op.destination && op.destination->ins.mnemonic==ZYDIS_MNEMONIC_CALL &&
                    (op.ins.mnemonic==ZYDIS_MNEMONIC_JMP || flags_test(op.ins.mnemonic)))
                    edges.emplace_back(*op.direct,ip);
            std::sort(edges.begin(),edges.end());
        }
        const auto edges=std::ranges::equal_range(*branches,pc,{},&Edge::first);
        if (edges.size()!=call.incoming) return false;
        auto first=edges.front().second,last=edges.back().second;
        if (at!=code.ops.begin()) {
            const auto &[ip,op]=*std::prev(at);
            if (ip+op.ins.length==pc && !terminal(op)) {
                if (edges.size()!=1) return false;
                last=pc;
            }
        }
        if (first>last) std::swap(first,last);
        inputs=before(first,entry(first),wanted);
        if (first!=last) {
            const auto other=before(last,entry(last),wanted);
            // Combining independent alternatives for several slots would
            // suggest pairings that no single path can supply.
            const bool single=std::has_single_bit(unsigned(site.inputs)) && !site.stack[0];
            for (unsigned i=0;i<inputs.size();++i) {
                if (inputs[i]==other[i]) continue;
                if (single && !inputs[i].empty() && !other[i].empty())
                    inputs[i]="one of {"+inputs[i]+", "+other[i]+"}";
                else inputs[i].clear();
            }
        }
    }
    bool any=false;
    for (unsigned i=0;i<inputs.size();++i) if (!inputs[i].empty()) {
        if (site.incomplete) {
            site.prepared|=static_cast<std::uint8_t>(1u<<i);
            inputs[i]=reg(static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+args[i]))+"="+inputs[i];
        }
        any=true;
    }
    return any;
}
} // namespace

static void collect_unwind_calls(const Image &image,std::span<const FlowInstruction> normal,std::uint32_t begin,
                                 std::uint32_t end,bool complete,const ExceptionPaths &paths,
                                 std::vector<NativeLine> &lines,bool terse,
                                 const FunctionCode *caller=nullptr,std::vector<NativeLine> *imports=nullptr) {
    if (image.project || !paths.gnu_roots || paths.paths.empty()) return;
    std::pmr::monotonic_buffer_resource storage;
    FunctionCode cleanup(&storage);
    CFGProtectedCalls pads(paths,normal,complete,caller ? caller->cfg_eh : nullptr);
    FunctionBody calls;
    const bool valid=walk_unwind_calls(image,begin,end,pads,cleanup,true,terse ? 512 : 4096,
                                      [&](auto ip,const FunctionOp &insn) {
        if (!insn.direct) {
            // Verify the same IAT/GOT operand as a normal point query. Keep
            // these transfers out of the direct callees' analysis budget.
            if (imports && insn.ins.mnemonic==ZYDIS_MNEMONIC_CALL && selected_call(image,ip,insn))
                calls.rows.push_back({.rva=ip,.kind=BodyRowKind::Assembly,.op=&insn,.text={}});
            return;
        }
        if (!relative_call(insn) || insn.linked() || insn.ins.length!=5 ||
            *insn.direct==ip+5 || image.at(*insn.direct,true).empty()) return;
        // Compact summaries supplement the normal body with local calls
        // whose input locations can be verified. Keep import bookkeeping
        // and bare transfers in the ordinary session.
        if (terse && (insn.no_return || !ordinary_import_thunk_name(image,*insn.direct).empty())) return;
        // A terminal CALL is still an addressable site. Keep the raw
        // transfer and its no-return marker without consuming any of
        // the argument budget for returning calls in other handlers.
        const auto kind=insn.no_return ? BodyRowKind::Assembly : BodyRowKind::Statement;
        calls.rows.push_back({.rva=ip,.kind=kind,.op=&insn,.text={}});
    });
    if (!valid || calls.rows.empty()) return;
    // A selected cleanup call is a single row. Include direct constants
    // written in this pad, even if the target has no complete signature.
    // Keep every declared landing pad as a barrier, including ranges
    // without an ordinary returning CALL in the main walk.
    // A checked teardown can authorize local pad assignments without
    // assuming that the normal indirect exit has a known destination.
    const bool local=complete || (!image.sysv_abi() && caller && restored_cleanup_writes(image,*caller));
    UnwindInputs prepared{image,cleanup,local,{},{}};
    prepared.entries.reserve(paths.paths.size());
    for (const auto &path:paths.paths) prepared.entries.push_back(path.entry);
    std::sort(prepared.entries.begin(),prepared.entries.end());
    prepared.entries.erase(std::unique(prepared.entries.begin(),prepared.entries.end()),prepared.entries.end());
    // Discovery can omit a protected range without a direct CALL.
    // Its entry is still a barrier for the local setup on another pad.
    observe_unwind_calls(image,cleanup,calls,prepared.entries);
    if (image.is_elf()) bind_sysv_imports(image,cleanup,calls);
    for (auto &call:calls.rows) {
        // A row is anchored at the CALL, never at the first protected
        // instruction or at another path's shared landing pad.
        if (!call.op->direct) {
            if (!cleanup.known_calls.contains(call.rva)) call.kind=BodyRowKind::Statement;
            imports->push_back({call.rva,"EH "+render_row(image,cleanup,calls,call,true)});
            continue;
        }
        const auto landing=prepared.entry(call.rva);
        const auto known=cleanup.known_calls.find(call.rva);
        UnwindInputs::Values inputs;
        const bool supplied=known!=cleanup.known_calls.end() &&
            prepared.collect(call.rva,landing,known->second,inputs);
        if (terse && !supplied && (known==cleanup.known_calls.end() || known->second.incomplete)) continue;
        FocusedCall focus;
        std::string prior;
        if (!terse && local && !image.sysv_abi() && landing && landing<call.rva && !call.op->no_return)
            prior=focused_call_literals(image,cleanup,calls,call.rva,call.rva,focus,true,landing);
        auto text=!supplied && !focus.present ? render_row(image,cleanup,calls,call,true) :
            render_call_site(image,cleanup,call,true,statement,update_expression,false,inputs,true,&focus);
        lines.push_back({call.rva,"EH "+text+prior});
    }
}

static NativeAnswer cleanup_call_page(const std::vector<NativeLine> &calls,const ExceptionPaths &paths,
                                      std::uint32_t pc,unsigned limit,unsigned skip) {
    const auto it=std::lower_bound(calls.begin(),calls.end(),pc,
        [](const auto &line,auto ip){return line.rva<ip;});
    if (it==calls.end() || it->rva!=pc) return no_call_page();
    NativeAnswer result;
    result.cleanup_call=true;
    result.scope="pseudo-C";
    if (paths.format.find("unverified")!=std::string::npos)
        result.scope+="; personality unverified";
    if (!skip && limit) result.lines.push_back(*it);
    return result;
}

// Wide functions already have a sorted graph. Reuse its call boundaries
// directly without expanding the normal path into full operand records.
NativeAnswer large_cleanup_call(const Image &image,const FlowListing &code,FlowRange range,
                                const ExceptionPaths &paths,std::optional<std::vector<NativeLine>> &cache,
                                std::uint32_t pc,unsigned limit,unsigned skip) {
    if (!range.end || code.ops.empty() || code.overlapping || code.resume) return no_call_page();
    if (!cache) {
        // This address-ordered list serves only explicit selections.
        auto &calls=cache.emplace();
        collect_unwind_calls(image,code.ops,range.start,*range.end,code.partial.empty(),paths,calls,false,nullptr,&calls);
    }
    return cleanup_call_page(*cache,paths,pc,limit,skip);
}

// A successful call_result is still in the integer evaluator's grammar:
// a single call binding, ordered read bindings, then the return. Reserve
// caller names before argN is substituted, never in formatted pseudo-C.
// Keep the entire callee spelling out of the operand walk, just as
// Project::name_values does for its original "v0 = " binding.
static std::string prepare_call_names(const Project &types,std::uint32_t start,std::span<NativeLine> rows) {
    using View=std::string_view;
    if (rows.size()<2 || types.mixed_read_names() || !rows.back().text.starts_with("return ")) return {};
    std::vector<View> reserved;
    for (unsigned i=0;;++i) {
        const auto name=types.parameter(start,i).name;
        if (name.empty()) break;
        if (name.size()>1 && name.front()=='v' && name[1]>='0' && name[1]<='9') reserved.push_back(name);
    }
    if (reserved.empty()) return {};
    const auto taken=[&](View name){return std::find(reserved.begin(),reserved.end(),name)!=reserved.end();};
    bool collision=false;
    const auto count=rows.size()-1;
    for (std::size_t i=0;i<count;++i) {
        const auto key="v"+std::to_string(i);
        if (!rows[i].text.starts_with(key+(i ? " = mem" : " = "))) return {};
        collision|=taken(key);
    }
    if (!collision) return {};
    auto &binding=rows.front().text;
    const auto open=binding.find('(');
    if (open==View::npos || open<=5 || open!=binding.rfind('(') || !binding.ends_with(')')) return {};
    reserved.push_back(View(binding).substr(5,open-5));
    std::map<std::string,std::string,std::less<>> names;
    unsigned next=0;
    for (std::size_t i=0;i<count;++i) {
        auto &name=names["v"+std::to_string(i)];
        do {name="v"+std::to_string(next++);} while (taken(name));
    }
    // These operands are from evaluate_call_tail, before field, parameter
    // or comment rendering. Replace complete generated IDs in one pass;
    // a relocated v0 must not be relocated again as an original v1.
    constexpr View word="_0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";
    for (auto &row:rows.subspan(1)) {
        auto &text=row.text;
        for (auto pos=text.find_first_of(word);pos!=text.npos;pos=text.find_first_of(word,pos)) {
            const auto tail=View(text).substr(pos);
            const auto token=tail.substr(0,tail.find_first_not_of(word));
            const auto it=names.find(token);
            if (it==names.end()) pos+=token.size();
            else {
                text.replace(pos,token.size(),it->second);
                pos+=it->second.size();
            }
        }
    }
    if (names.at("v0")=="v0") return {};
    // Keep the raw call target, not a prefix re-discovered after rewriting.
    // Only its generated argument list needs the normal substitutions.
    auto prefix=names.at("v0")+binding.substr(2,open-1);
    binding.erase(0,open+1);
    return prefix;
}

bool listed_call(const Image &image,const FlowInstruction &item,BodyFormat format,const TransferNotes *transfers) {
    FunctionOp op;
    if (item.flow!=Flow::Call || !decode_listed(image,item,image.at(item.ip,true),op,intel_decoder())) return false;
    if (format.require_call) return selected_call(image,item.ip,op,transfers);
    return item.length==5 && relative_call(op) && (!format.direct_ref_target || op.direct==format.direct_ref_target);
}

NativeAnswer explain_function(const Image &image, std::uint32_t start, std::optional<std::uint32_t> end,
                              NativeMode mode, std::uint32_t limit, std::uint32_t skip, RecentFunction *recent, bool fragment,
                              bool *large,BodyFormat format,const FlowListing *listing,FieldCache *cache,
                              const ExceptionPaths *exception_paths,SelectedArm arm,discovery::LayoutEvidence *evidence) {
    NativeAnswer error;
    if (image.at(start, true).empty()) {
        error.error = "address has no executable file bytes";
        return error;
    }
    std::array<std::byte, 4096> buffer;
    std::pmr::monotonic_buffer_resource storage(buffer.data(), buffer.size());
    FunctionCode local(&storage);
    const bool fresh=!recent || !recent->matches(start,end,fragment,mode) || recent->code->switch_parent!=arm.owner ||
        (format.maps_input() && ((recent->checked_leaf && !recent->mapped_leaf) ||
         (recent->body && recent->body->alternatives_checked && !recent->body->track_sources)));
    if (fresh && recent)
        recent->reset(start);
    auto &code = recent ? *recent->code : local;
    local.layout_evidence=evidence;
    if (fresh) {
        code.fragment = fragment;
        code.switch_parent=arm.owner;
        const auto split_budget=mode==NativeMode::Fields && end && !fragment && image.is_elf() ? 8192u : 0u;
        const bool replayed=listing && end && !fragment && replay_listing(image,start,*end,*listing,code,split_budget);
        std::vector<std::uint32_t> clashes;
        if (!replayed) discover(image,start,end,recent || mode!=NativeMode::FunctionAssembly,code,true,4096,split_budget,
                                TransferView::Full,nullptr,&clashes,arm.listing);
        const auto local_overlap=[&] {
            if (!code.jumps.empty() || code.switches.empty() || code.resume_rva) return false;
            std::ranges::sort(clashes);
            clashes.erase(std::unique(clashes.begin(),clashes.end()),clashes.end());
            std::vector<FlowInstruction> ops;
            ops.reserve(code.ops.size());
            for (const auto &[ip,op]:code.ops) ops.push_back(op.as_flow(ip,image.pe.subsystem));
            return keep_closed_dispatch(image,code.switches,ops,clashes);
        };
        if ((!code.switches.empty() || !code.jumps.empty()) && code.overlap && !local_overlap()) {
            code.ops.clear();
            code.switches.clear();
            code.transfers.clear();
            code.jumps.clear();
            code.partial.clear();
            code.conditional_jump=0;
            code.resume_rva.reset();
            code.has_targets = false;
            discover(image,start,end,recent || mode!=NativeMode::FunctionAssembly,code,false,4096,split_budget);
        }
        finish_transfers(image,start,code,replayed);
    }
    attach_exception_graph(code,end,exception_paths);
    if (large && (code.apx || code.ops.size()>4096 || (code.resume_rva && code.ops.size()==4096))) {
        *large=true;
        return {};
    }
    if (code.apx && mode!=NativeMode::Fields)
        return apx_assembly_page(image,{start,end},limit,skip,format,listing);
    if (code.ops.empty()) {
        error.error = "could not decode function entry";
        return error;
    }
    const auto &fmt = intel_decoder().formatter;
    RecentFunction::CleanupCalls local_calls;
    auto &cleanup=recent ? recent->unwind : local_calls;
    auto unwind=[&](bool terse) -> const std::vector<NativeLine> & {
        auto &calls=terse ? cleanup.compact : cleanup.full;
        if (!calls) {
            auto &lines=calls.emplace();
            if (!code.bound || code.fragment || code.overlap || code.windowed ||
                code.inferred || code.resume_rva || image.project || exception_paths->paths.empty()) return lines;
            std::vector<FlowInstruction> normal;
            normal.reserve(code.ops.size());
            for (const auto &[ip,op]:code.ops) normal.push_back(op.as_flow(ip,image.pe.subsystem));
            collect_unwind_calls(image,normal,start,*code.bound,code.partial.empty(),*exception_paths,lines,terse,
                                 &code,terse ? nullptr : &cleanup.imports);
        }
        return *calls;
    };
    if (format.require_call) {
        if (code.overlap) return no_call_page();
        const auto site=code.ops.find(format.call_site);
        if (site!=code.ops.end()) {
            const bool complete=end && !fragment && !code.resume_rva && code.partial.empty();
            if (!selected_call(image,format.call_site,site->second,complete ? &code.transfers : nullptr))
                return no_call_page();
        } else {
            // A call shared by independently entered landing pads has no
            // single ordinary predecessor or meaningful adjacent rows.
            // Reuse the same checked, address-ordered cleanup facts that
            // supplement the normal view. Even a bare transfer is useful
            // when its exact PC was requested.
            if (!exception_paths || !exception_paths->gnu_roots) return no_call_page();
            const auto &calls=unwind(false);
            if (std::ranges::binary_search(cleanup.imports,format.call_site,{},&NativeLine::rva))
                return cleanup_call_page(cleanup.imports,*exception_paths,format.call_site,limit,skip);
            return cleanup_call_page(calls,*exception_paths,format.call_site,limit,skip);
        }
    }
    std::string scope;
    if (fragment)
        scope += "; fragment from +0x" + hex_rva(start);
    if (!code.partial.empty())
        scope += "; partial: " + code.partial;
    if (!format.require_call) append_conditional_jump(scope,code.conditional_jump);
    if (mode!=NativeMode::Fields) append_return_gap(scope,image,code);
    if (mode == NativeMode::FunctionAssembly) {
        auto result=assembly_page(fmt,image,code,std::move(scope),limit,skip,recent!=nullptr,recent);
        qualify_stack_dispatch(result,code.switches,true);
        return result;
    }
    auto assembly_view=[&](std::string detail,BodyFormat page,unsigned outline=0,bool compact=true,
                           FunctionBody *point=nullptr) {
        // Assembly is paged by instruction, including when multiple
        // consecutive instructions share a single JSON record.
        std::size_t first=skip;
        if (page.call_site!=UINT32_MAX && !skip && limit>outline) {
            const auto site=page.focus_source && !code.overlap && !code.resume_rva ?
                code.ops.find(page.call_site) : direct_site(image,code,page);
            if (site!=code.ops.end()) {
                const auto index=static_cast<std::size_t>(std::distance(code.ops.cbegin(),site));
                const auto head=limit-outline;
                if (index>=head) first=head+((index-head)/limit)*limit;
            }
        }
        auto result=assembly_page(fmt,image,code,std::move(detail),first!=skip ? limit : limit-outline,
                                  first,compact || recent,recent,compact,point,page.source_map);
        if (first!=skip) result.selected_page_skip=static_cast<std::uint32_t>(first);
        return result;
    };
    // Go can return several registers and can use ABI0 wrappers. A
    // function extent does not by itself identify either calling sequence.
    const bool go=image.go_code(start);
    if (go) scope+="; Go registers";
    const Project *types=go ? nullptr : image.project.get();
    if (!fragment && !code.types_checked) {
        if (!go && (!types || !types->typed(start))) code.automatic_types=Project::automatic(image,start,&code.return_hint);
        if (const auto *info=code.automatic_types ? code.automatic_types.get() : types) info->bind(image,start,code);
        code.types_checked=true;
    }
    // Dropping only the names would still number the registers as SysV
    // arguments, despite direct evidence against that order.
    if ((mode==NativeMode::Explain || mode==NativeMode::Decompile) && code.automatic_types &&
        code.automatic_types->local_variables().input_conflict)
        return assembly_view(scope+"; DWARF input locations conflict with SysV",format,0,false);
    if (code.automatic_types) {
        types=code.automatic_types.get();
        scope.append("; ").append(types->description());
    } else if (code.return_hint.known() && mode!=NativeMode::Fields) scope+="; "+code.return_hint.description();
    else if (!fragment && !go && !types && image.pdb) {
        const auto name=image.pdb->public_only(image,start);
        if (!name.empty()) scope+="; PDB public "+name+" (no signature)";
    }
    if (mode==NativeMode::Fields) {
        const auto ordinary=code.observations ? code.observations->size() : Project{}.query_fields(image,start,code,listing);
        if (evidence) {
            evidence->finish(code);
            return {};
        }
        if (!code.field_calls.empty()) {
            auto &all=*code.observations;
            const auto local=all.size();
            if (types) forwarded_fields(image,*types,code);
            else forwarded_fields(image,Project{},code,cache);
            // Local alias assumptions must not displace independently
            // verified calls on the first page.
            if (!image.sysv_abi() && ordinary<local && local<all.size())
                std::rotate(all.begin()+ordinary,all.begin()+local,all.end());
        }
        const auto &rows=*code.observations;
        NativeAnswer answer;
        const auto first=std::min<std::size_t>(rows.size(),skip);
        const auto end_row=first+std::min<std::size_t>(limit,rows.size()-first);
        answer.lines.assign(rows.begin()+first,rows.begin()+end_row);
        answer.limited=end_row<rows.size();
        answer.scope=rows.empty() ? (go ? "no confirmed register fields" : "no confirmed argument fields") :
                                   "observed field accesses";
        if (!code.field_scope.empty()) answer.scope=code.field_scope;
        if (code.field_limit) answer.scope+="; partial: callee budget";
        qualify_stack_dispatch(answer,code.switches);
        if (!go && !rows.empty()) answer.scope+=image.sysv_abi() ? "; SysV integer inputs" : "; Win64 inputs";
        answer.scope+=scope;
        return answer;
    }
    const bool declared=types && types->typed(start) &&
                        !(code.automatic_types && code.return_hint.floating_bits());
    const auto width=declared ? types->return_width(start) : code.return_hint.gpr_bits();
    const bool no_result=declared ? !width : code.return_hint.is_void();
    const auto fp_width=code.return_hint.floating_bits();
    const bool result_known=declared || code.return_hint.known();
    if (mode==NativeMode::Explain && !go && !fragment && (!result_known || width==64) &&
        code.ops.size()>=64 && !code.automatic_types && !(exception_paths && exception_paths->gnu_roots)) {
        SeriesView local_series;
        auto &series=recent ? recent->series : local_series;
        if (auto result=series.page(image,{start,end},code,limit,skip,format)) return std::move(*result);
    }
    std::string pointer_return;
    if (!go && !fragment && (!result_known || width==64) && code.ops.size()==2 && code.partial.empty()) {
        const auto &op = code.ops.begin()->second;
        const auto &[last, ret] = *code.ops.rbegin();
        if (start + op.ins.length == last && ret.ins.mnemonic == ZYDIS_MNEMONIC_RET &&
            ret.ins.meta.branch_type == ZYDIS_BRANCH_TYPE_NEAR && !ret.ins.operand_count_visible &&
            !((op.ins.attributes | ret.ins.attributes) & special_prefix) &&
            op.ins.mnemonic == ZYDIS_MNEMONIC_LEA && op.ops[0].type == ZYDIS_OPERAND_TYPE_REGISTER &&
            op.ops[0].reg.value == ZYDIS_REGISTER_RAX && op.ops[1].type == ZYDIS_OPERAND_TYPE_MEMORY &&
            op.ops[1].mem.base == ZYDIS_REGISTER_RIP) {
            const auto address = std::int64_t(last) + op.ops[1].mem.disp.value;
            if (address >= 0 && address < image.pe.image_size) {
                const auto rva = static_cast<std::uint32_t>(address);
                pointer_return = image.data_operand(rva);
                const auto preview = image.literal(rva);
                // A printable byte prefix does not establish the pointed-to type.
                if (!preview.empty()) pointer_return += " /* bytes " + preview + " */";
            }
        }
    }
    if (pointer_return.empty() && mode == NativeMode::Explain && code.ops.size() <= 2 && code.ops.begin()->first==start &&
        !result_known && terminal(code.ops.rbegin()->second)) {
        const auto &head = code.ops.begin()->second;
        if (std::none_of(head.ops, head.ops + head.ins.operand_count_visible,
                         [](const auto &op) {return op.type == ZYDIS_OPERAND_TYPE_MEMORY;}))
            return assembly_view(std::move(scope),format);
    }

    std::optional<std::string> local_leaf;
    std::vector<NativeLine> local_fields,local_compact;
    FloatResult local_float;
    unsigned local_narrow=0;
    auto &narrow_result = recent ? recent->narrow_result : local_narrow;
    auto &float_result = recent ? recent->float_result : local_float;
    auto &leaf = recent ? recent->leaf : local_leaf;
    auto &detailed = recent ? recent->fields : local_fields;
    auto &compact_fields = recent ? recent->compact_fields : local_compact;
    std::vector<NativeSourceMap> local_sources;
    auto &leaf_sources=recent ? recent->leaf_sources : local_sources;
    if (!go && !fragment && (!recent || !recent->checked_leaf)) {
        auto &fields=detailed;
        // A known result selects the corresponding register class only.
        // For void functions a surviving scratch value is not a result.
        if (!no_result && !fp_width) {
            leaf=pointer_return.empty() ? leaf_return(code,start,image.sysv_abi(),fields,&image,width,
                                                        format.maps_input() ? &leaf_sources : nullptr) :
                                         std::optional{pointer_return};
        }
        if (leaf && fields.empty() && !types) ir::linear_result(image,code,start,width,*leaf);
        if (!leaf && !no_result && !width) {
            leaf=float_leaf(image,code,start,float_result,fields,format.maps_input() ? &leaf_sources : nullptr);
            if (fp_width && float_result.bits!=fp_width) {
                leaf.reset();
                fields.clear();
                leaf_sources.clear();
                float_result={};
            }
        }
        if (!leaf && !width && !fp_width)
            fields=field_stores(code,start,image.sysv_abi(),image.project ? nullptr : &compact_fields);
        ScalarCalls scalar_calls;
        bool projected_call_result=false;
        if (!no_result && !fp_width && !leaf && fields.empty()) {
            leaf=call_result(image,code,start,fields,width,scalar_calls);
            projected_call_result=leaf.has_value();
        }
        if (!no_result && !fp_width && !leaf && fields.empty())
            leaf=scalar_flow(image,code,start,width,fields,compact_fields,format.maps_input() ? &leaf_sources : nullptr,scalar_calls);
        if (leaf && width<64) narrow_result=width;
        if (!image.sysv_abi() && (!fields.empty() || (leaf && (float_result.bits || leaf->find("arg")!=leaf->npos))) &&
            image.vectorcall_entry(start)) {
            leaf.reset();
            fields.clear();
            compact_fields.clear();
            leaf_sources.clear();
            float_result={};
        }
        if (types && pointer_return.empty() && !float_result.bits) {
            const auto prefix=projected_call_result && leaf ? prepare_call_names(*types,start,fields) : std::string{};
            types->name_values(start,code,fields,leaf ? &*leaf : nullptr);
            if (!prefix.empty()) fields.front().text.insert(0,prefix);
        }
        if (types && !compact_fields.empty())
            types->name_values(start,code,compact_fields,nullptr);
        if (recent) {
            recent->checked_leaf = true;
            recent->mapped_leaf = format.maps_input();
        }
    }
    const auto &fields=mode==NativeMode::Explain && !compact_fields.empty() ? compact_fields : detailed;
    const char *abi = image.sysv_abi() ? "assumes SysV integer arguments" : "assumes Win64 arguments";
    const char *result_scope=narrow_result==8 ? "; AL result" : narrow_result==16 ? "; AX result" :
                             narrow_result==32 ? "; EAX result" : "; RAX result";
    if (!fields.empty()) {
        NativeAnswer answer;
        answer.scope = "pseudo-C" + scope;
        if (leaf) answer.scope += float_result.bits ? "; XMM0.f" + std::to_string(float_result.bits) + " low lane" : result_scope;
        if (std::any_of(fields.begin(), fields.end(), [](const auto &row){return row.text.find("arg")!=row.text.npos;}))
            answer.scope.append(leaf ? ", " : "; ").append(abi);
        if (float_result.file_constants) answer.scope += ", file constants";
        auto first = std::min<std::size_t>(skip, fields.size());
        if (format.require_call && !skip) {
            const auto at=std::find_if(fields.begin(),fields.end(),[&](const auto &r){return r.rva==format.call_site;});
            if (at==fields.end() || !limit) return no_call_page();
            first=static_cast<std::size_t>(at-fields.begin())/limit*limit;
            if (first!=skip) answer.selected_page_skip=static_cast<std::uint32_t>(first);
        } else if (format.focus_source && !skip && limit && !code.overlap && !code.resume_rva) {
            const auto view=unsigned(&fields==&compact_fields);
            const auto *map=view<leaf_sources.size() ? &leaf_sources[view] : nullptr;
            if (const auto at=source_scalar_row(fields,map,format.call_site)) {
                first=*at/limit*limit;
                if (first) answer.selected_page_skip=static_cast<std::uint32_t>(first);
            }
        }
        const auto last = first + std::min<std::size_t>(limit, fields.size() - first);
        answer.limited = last < fields.size();
        if (first < last) {
            const auto *notes=comments(image);
            // A cold block can load a value and jump back to an earlier
            // return. Keep execution order for rendering, address order
            // for comment ownership. Only small leaf expressions reorder.
            std::vector<std::size_t> order;
            if (notes && !std::is_sorted(fields.begin(),fields.end(),[](const auto &a,const auto &b){
                    return a.rva<b.rva;
                })) {
                order.reserve(fields.size());
                for (std::size_t j=0;j<fields.size();++j) order.push_back(j);
                std::sort(order.begin(),order.end(),[&](auto a,auto b){
                    return std::pair{fields[a].rva,a}<std::pair{fields[b].rva,b};
                });
            }
            auto &line = answer.lines.emplace_back(NativeLine{fields[first].rva, {}});
            for (auto i = first; i < last; ++i) {
                const auto &text = fields[i].text;
                if (format.source_map) {
                    std::span<const std::uint32_t> inputs;
                    const auto view=unsigned(&fields==&compact_fields);
                    if (view<leaf_sources.size() && leaf_sources[view].ends.size()==fields.size()) {
                        const auto &map=leaf_sources[view];
                        const auto begin=i ? map.ends[i-1] : 0;
                        inputs=std::span(map.rvas).subspan(begin,map.ends[i]-begin);
                    }
                    map_scalar_row(answer,code,fields[i],inputs);
                }
                if (i > first) line.text += '\n';
                if (!types || types!=image.project.get() || !compact_fields.empty() ||
                    !append_scalar_call(line.text,*types,start,code,fields,fields[i]))
                    line.text += text;
                if (mode == NativeMode::Decompile && !text.ends_with('{') && !text.ends_with('}'))
                    line.text += text == "ret" ? "();" : ";";
                if (notes) {
                    const auto index=order.empty() ? i : std::size_t(std::find(order.begin(),order.end(),i)-order.begin());
                    row_comments(*notes,code,line,index,fields.size(),[&](std::size_t j){
                        return fields[order.empty() ? j : order[j]].rva;
                    });
                }
            }
        }
        return answer;
    }
    std::optional<FunctionBody> local_body;
    auto &body = recent ? recent->body : local_body;
    bool assembly=false;
    auto prepare_body=[&] {
        if (!body) {
            const bool complete=!code.fragment && !code.overlap && code.partial.empty() && code.ops.begin()->first==start;
            if (complete && types) bind_stack_inputs(image,*types,code);
            body.emplace(plan_body(image,code,start,mode==NativeMode::Explain && !go));
            // For a leaf expression trial, preserve the common return
            // until the switch analysis has seen every path to it.
            if (complete && !go && !leaf) {
                if (exception_paths && !image.project && !code.inferred && !code.windowed && code.bound)
                    code.separate_cleanup=separate_cleanup(code,*exception_paths);
                compact_frame(image,code,*body);
            }
        }
        const bool first_explain=mode==NativeMode::Explain && !body->alternatives_checked;
        // Share the helper cache and one instruction budget across both
        // compact passes, without allocating them on later pages.
        std::optional<CallFlags> proof;
        if (first_explain) {
            body->track_sources=format.maps_input();
            if (code.ops.begin()->first==start || (body->split_entry && !go)) {
                layout_branches(image,code,*body,go);
                if (go) compact_go_stack(image,code,*body);
                if (!body->alternatives.empty()) {
                    RepeatedCalls calls;
                    body->has_short_assembly=false;
                    for (auto id:body->compact_rows) {
                        auto &row=body->compact_at(id);
                        body->has_short_assembly|=row.short_assembly();
                        calls.mark(image,code,row);
                    }
                }
            }
            compact_labels(image,code,*body,proof.emplace(image));
            // Compare what the caller will actually read. Deciding before
            // first-use and move folding prices expanded vector operations
            // and every saved register even when they become one expression.
            if (!go && !body->prefer_assembly.value_or(false)) {
                compact_first_uses(image,code,*body,*proof);
                group_moves(image,code,*body);
                if (!code.switches.empty()) compact_case_updates(image,code,*body);
                if (code.back_edge) structure_cycles(image,code,*body,true);
                compact_key_chains(image,code,*body);
            }
            body->alternatives_checked=true;
        }
        if (mode==NativeMode::Decompile && !go && !body->ordered_checked) {
            if (!code.switches.empty()) order_case_updates(image,code,*body);
            if (code.back_edge) structure_cycles(image,code,*body,false);
            ir::ordered_expressions(image,code,*body);
            ir::value_runs(image,code,*body,format_statement);
            ir::ordered_regions(image,code,*body,[&](BodyRow row) {
                return render_row(image,code,*body,row,false);
            });
            body->ordered_checked=true;
        }
        assembly=mode==NativeMode::Explain && code.operand_names.empty() && prefer_assembly(image,code,*body);
    };
    // An expression can repeat the same predicate or index calculation
    // many times. Compare with the original structured statements, before
    // falling back to assembly solely because the tree grew too large.
    auto prefer_dispatch=[&] {
        if (!code.has_targets || result_known || float_result.bits ||
            image.project || !code.operand_names.empty()) return false;
        const auto choices=std::count(leaf->begin(),leaf->end(),'?');
        const bool expanded=choices && leaf->size()>120;
        if (!expanded && choices<3) return false;
        if (mode!=NativeMode::Explain) {
            // Retain the actual decision tree in the detailed view. A
            // compact switch is only a presentation of the comparisons,
            // not proof of a machine dispatch. Count real branches too
            // so repeated CMOVs keep their expression.
            if (mode!=NativeMode::Decompile || choices<3 || !expanded || !code.switches.empty() ||
                std::ranges::count_if(code.ops,[](const auto &p) {
                    return p.second.ins.meta.category==ZYDIS_CATEGORY_COND_BR;
                })<3) return false;
            prepare_body();
            return !body->uses_assembly(false);
        }
        prepare_body();
        if (assembly || (!body->choice_layout && (!expanded || body->uses_assembly(true)))) return false;
        const auto cost=estimate(*leaf);
        const auto &rows=body->compact_rows;
        const auto price=[&](BodyRow &row) {return line_cost(render_row(image,code,*body,row,true));};
        const auto other=rows.empty() ? sampled_cost(body->rows.begin(),body->rows.size(),32,price,cost) :
            sampled_cost(rows.begin(),rows.size(),32,[&](auto id) {return price(body->compact_at(id));},cost);
        return body->choice_layout ? other<cost : other<cost*3/4;
    };
    if (leaf && !prefer_dispatch()) {
        const std::string expression = "return " + *leaf + (mode == NativeMode::Explain ? "" : ";");
        std::string detail;
        if (pointer_return.empty()) {
            detail = float_result.bits ? "; XMM0.f" + std::to_string(float_result.bits) + " low lane" : result_scope;
            if (leaf->find("arg") != leaf->npos)
                detail.append(", ").append(abi);
            if (float_result.file_constants) detail += ", file constants";
        }
        // Prefer short field expressions with explicit argument, width and
        // pointer depth, including two-instruction accessors.
        const bool accessor = leaf->size() <= 120 && leaf->find("arg") != leaf->npos &&
            (leaf->find("mem") != leaf->npos || leaf->find("f32[") != leaf->npos || leaf->find("f64[") != leaf->npos);
        if (mode == NativeMode::Explain && pointer_return.empty() && !accessor && !result_known) {
            // Both forms have an anchored row. "pseudo-C" adds one token to
            // the representation label before the return/ABI qualifications.
            const auto expression_cost = estimate(expression);
            const auto cost = 2 + expression_cost + estimate(detail);
            if (cost >= 2 * code.ops.size()) {
                // Both answers carry the first evidence address. Further
                // block addresses and ABI qualifiers affect only one choice.
                std::size_t assembly = 0;
                bool head = true;
                std::uint32_t after = 0;
                for (const auto &[ip, op] : code.ops) {
                    assembly += 1 + estimate(instruction_text(fmt, image, ip, op, true));
                    if (ip!=start && (head || ip != after || op.incoming))
                        assembly += anchor_cost(ip);
                    if (assembly > cost)
                        break;
                    head = terminal(op) || op.ins.meta.category == ZYDIS_CATEGORY_COND_BR;
                    after = ip + op.ins.length;
                }
                // A short expression can make an implicit carry, flag
                // dependency or merge with untouched register bits explicit.
                // Keep large or repeated expressions subject to the cost limit.
                const bool dependent = leaf->size() <= 96 && expression_cost <= assembly + 8 &&
                    std::any_of(code.ops.begin(), code.ops.end(), [](const auto &row) {
                        const auto &ins = row.second.ins;
                        const auto &dst=row.second.ops[0];
                        return ins.mnemonic == ZYDIS_MNEMONIC_SBB || ins.mnemonic == ZYDIS_MNEMONIC_ADC ||
                            (ins.operand_count_visible == 2 && branch_for_select(ins.mnemonic) != ZYDIS_MNEMONIC_INVALID) ||
                            (ins.mnemonic==ZYDIS_MNEMONIC_MOV && dst.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                             (dst.size==8 || dst.size==16));
                    });
                // One delimiter can merge with either the statement or
                // the enclosing JSON. Break such ties in favor of the
                // single expression if its body really is shorter.
                const bool tied=expression_cost<assembly && cost==assembly+1;
                if (cost > assembly && !tied && !dependent)
                    return assembly_view(std::move(scope),format);
            }
        }
        NativeAnswer answer;
        answer.scope = "pseudo-C" + scope + detail;
        const auto *notes=comments(image);
        const auto after=std::uint64_t(code.ops.rbegin()->first)+1;
        if (mode == NativeMode::Explain) {
            if (!skip && limit) {
                answer.lines.push_back({start, expression});
                if (format.source_map) map_expression_row(answer,code,expression,true,leaf_sources);
                if (notes) notes->append_comments(answer.lines.back(),code,start,start,after);
            }
            return answer;
        }
        const std::array<std::string, 3> rows{"fn_" + hex_rva(start) + " {", "  " + expression, "}"};
        const auto first = std::min<std::size_t>(skip, rows.size());
        const auto last = first + std::min<std::size_t>(limit, rows.size() - first);
        answer.limited = last < rows.size();
        if (first < last) {
            auto &line = answer.lines.emplace_back(NativeLine{start, {}});
            line.comments_rendered=notes!=nullptr;
            for (auto i=first;i<last;++i) {
                if (i>first) line.text+='\n';
                line.text+=rows[i];
                if (format.source_map) map_expression_row(answer,code,rows[i],i==1,leaf_sources);
                if (!notes || i>1) continue;
                const auto tail=std::uint64_t(start)+1;
                notes->append_comments(line,code,start,i ? tail : start,i ? after : tail);
            }
        }
        return answer;
    }

    if (!leaf) prepare_body();
    else if (!body->candidate_bits) scope+=result_scope;
    if (assembly && !go && !fragment && !result_known && !image.project && !code.automatic_types &&
        !format.require_call && !(exception_paths && exception_paths->gnu_roots)) {
        const auto program=ordered_scalars(image,code,start,float_result);
        if (!program.rows.empty()) {
            std::string detail;
            if (program.fp_bits) detail="; XMM0.f"+std::to_string(program.fp_bits)+" low lane";
            if (program.gpr_bits) detail=program.gpr_bits==8 ? "; AL result" :
                program.gpr_bits==32 ? "; EAX result" : "; RAX result";
            if (std::any_of(program.rows.begin(),program.rows.end(),[](const auto &row) {
                    return row.text.find("arg")!=row.text.npos;
                })) detail.append(detail.empty() ? "; " : ", ").append(abi);
            if (program.file_constants) detail+=", file constants";
            auto cost=estimate(detail);
            for (const auto &row:program.rows) cost+=line_cost(row.text);
            std::size_t plain=0;
            for (const auto &[ip,op]:code.ops) {
                plain+=line_cost(instruction_text(intel_decoder().formatter,image,ip,op,true));
                if (plain>cost) break;
            }
            if (plain>cost) {
                NativeAnswer answer;
                answer.scope="pseudo-C"+scope+detail;
                auto first=std::min<std::size_t>(skip,program.rows.size());
                if (format.focus_source && !skip && limit && !code.overlap && !code.resume_rva) {
                    if (const auto at=source_scalar_row(program.rows,&program.sources,format.call_site)) {
                        first=*at/limit*limit;
                        if (first) answer.selected_page_skip=static_cast<std::uint32_t>(first);
                    }
                }
                const auto stop=first+std::min<std::size_t>(limit,program.rows.size()-first);
                answer.limited=stop<program.rows.size();
                if (first<stop) {
                    auto &line=answer.lines.emplace_back(NativeLine{program.rows[first].rva,{}});
                    for (auto i=first;i<stop;++i) {
                        const auto &row=program.rows[i];
                        if (i>first) line.text+='\n';
                        line.text+=row.text;
                        if (format.source_map) {
                            const auto &map=program.sources;
                            const auto begin=i ? map.ends[i-1] : 0;
                            map_scalar_row(answer,code,row,std::span(map.rvas).subspan(begin,map.ends[i]-begin));
                        }
                    }
                }
                return answer;
            }
        }
    }

    NativeAnswer navigation;
    auto &outline=navigation.lines;
    const bool overview=format.overview && mode==NativeMode::Explain && !fragment && !skip && limit>=default_native_limit;
    if (overview) {
        if (!code.switches.empty())
            outline=switch_outline(code.switches,true,[&](auto ip){return code.ops.contains(ip);},
                                   image.is_elf() ? FlowRange{start,end} : FlowRange{});
        else if (!assembly && limit==default_native_limit) {
            navigation=library_outline(image,code,*body,format.source_map);
            if (auto row=rich_cycle(code,*body)) outline.push_back(std::move(*row));
        }
    }
    const auto count=static_cast<unsigned>(outline.size());
    const bool hint=format.call_site!=UINT32_MAX && (!fragment || format.focus_source) && !code.inferred &&
        !code.windowed && !code.overlap && !code.resume_rva && !body->split_entry &&
        (format.focus_source || !image.symbols || (code.partial.empty() && code.switches.empty() &&
                            code.jumps.empty() && code.transfers.empty()));
    const BodyFormat page_format{count!=0,format.terse,hint || format.require_call ? format.call_site : UINT32_MAX,
                                 format.direct_ref_target,format.require_call,format.source_map,hint && format.focus_source,format.split_blocks};
    NativeAnswer answer;
    if (assembly) {
        const bool point=page_format.require_call && !skip && limit==1 && !count && !go &&
            !image.project && !image.sysv_abi() && !format.overview;
        answer=assembly_view(std::move(scope),page_format,count,true,point ? &*body : nullptr);
    } else {
        answer=body_page(image,code,*body,std::move(scope),mode,limit-count,skip,page_format,
                         overview && limit==default_native_limit && (!count || code.switches.empty()),count);
        if (!answer.error.empty()) return answer;
        if (!answer.limited && mode==NativeMode::Explain && exception_paths && exception_paths->gnu_roots) {
            const auto &calls=unwind(format.terse);
            const auto size=body->compact_rows.empty() ? body->rows.size() : body->compact_rows.size();
            const auto first=answer.selected_page_skip.value_or(skip);
            const auto rows=limit-(answer.selected_page_skip ? 0u : count);
            const auto after=std::uint64_t(first)+rows;
            auto i=first>size ? first-size : 0;
            for (;i<calls.size() && size+i<after;++i) {
                answer.lines.push_back(calls[i]);
                if (format.source_map) map_assembly_row(answer,calls[i].rva);
            }
            answer.limited=i<calls.size();
        }
    }
    if (count && !answer.selected_page_skip) {
        answer.lines.insert(answer.lines.begin(),std::make_move_iterator(outline.begin()),std::make_move_iterator(outline.end()));
        if (!navigation.sources.empty())
            answer.sources.insert(answer.sources.begin(),std::make_move_iterator(navigation.sources.begin()),
                                  std::make_move_iterator(navigation.sources.end()));
        answer.outline_rows=count;
    }
    answer.resume_rva = code.resume_rva;
    if (!skip && !format.require_call) discovery::describe_shape(image,code,answer);
    qualify_stack_dispatch(answer,code.switches);
    if (!assembly && !fragment && !image.legacy_text && code.conditional_jump && !code.overlap &&
        !format.require_call && !format.focus_source && !answer.limited && !answer.resume_rva &&
        !(exception_paths && exception_paths->gnu_roots)) {
        answer.arm_site=code.conditional_jump;
        answer.arm_base=static_cast<unsigned>(body->view_size(mode==NativeMode::Explain));
    }
    return answer;
}

bool discover_local_body(const Image &image,std::uint32_t start,std::uint32_t end,FunctionCode &out,
                         unsigned budget,LocalBody kind) {
    if (start>=end || !budget || !out.ops.empty()) return false;
    const auto status=discover(image,start,end,true,out,false,budget,0,TransferView::Edges,
                               nullptr,nullptr,nullptr,kind==LocalBody::Leaf);
    if (status!=WalkEnd::Complete || out.ops.empty() || out.overlap || !out.partial.empty() ||
        !out.transfers.empty() || !out.switches.empty() || !out.jumps.empty()) return false;
    link_targets(out);
    return true;
}
} // namespace dfa::native
