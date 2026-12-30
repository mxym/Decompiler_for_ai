#include "native_flow.hpp"
#include "cfg/transfer_coverage.hpp"
#include "native_cppname.hpp"
#include "gpu_device.hpp"
#include "native_abi.hpp"
#include "native_apx.hpp"
#include "native_branch.hpp"
#include "native_conditions.hpp"
#include "native_decode.hpp"
#include "native_dominance.hpp"
#include "native_entry_reads.hpp"
#include "native_exception.hpp"
#include "native_field_listing.hpp"
#include "native_dispatch_targets.hpp"
#include "native_function.hpp"
#include "native_function_cfg.hpp"
#include "native_micro_ir.hpp"
#include "native_register_ssa.hpp"
#include "native_call_predecessors.hpp"
#include "native_local.hpp"
#include "native_noreturn.hpp"
#include "native_outline.hpp"
#include "native_resume.hpp"
#include "native_value_bits.hpp"
#include "native_xref_step.hpp"
#include "native_xref_indirect.hpp"
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cstring>
#include <future>
#include <list>
#include <mutex>
#include <set>
#include <stdexcept>
#include <tuple>
#include <unordered_map>

namespace dfa::native {
namespace {
constexpr std::uint32_t missing = UINT32_MAX;
using Op = FlowInstruction;
Op decode(const Image &image, std::uint32_t ip, std::span<const std::uint8_t> bytes, int descriptor,FlowListing *listing=nullptr) {
    Op op{ip};
    if (descriptor > 0) {
        op.length = descriptor & 15;
        const unsigned kind = descriptor >> 4;
        if (op.length > bytes.size()) {
            if (listing) listing->truncated=true;
            op.length = 0;
            return op;
        }
        if (kind == 1)
            op.flow = Flow::Stop;
        if (kind >= 2) {
            op.flow = kind <= 3 ? Flow::Jump : kind <= 5 ? Flow::Conditional : Flow::Call;
            const bool short_disp = kind == 2 || kind == 4;
            const auto delta = short_disp ? static_cast<std::int8_t>(bytes[op.length - 1])
                                          : xref::detail::signed32(bytes.data() + op.length - 4);
            set_flow_target(op,delta,image);
        }
        return op;
    }
    if (bytes.size() >= 15) {
        const auto window = bytes.first<15>();
        auto step = descriptor < 0 ? xref::common_step(window) : xref::Step{};
        if (!step.length) step = xref::extra_step(window);
        // The full decoder distinguishes interrupts from undefined opcodes.
        if (step.length && step.kind != xref::Trap) {
            op.length = static_cast<std::uint8_t>(step.length);
            if (step.kind == xref::Return)
                op.flow = Flow::Stop;
            if (step.kind == xref::Jump || step.kind == xref::Conditional || step.kind == xref::Call) {
                op.flow = step.kind == xref::Jump   ? Flow::Jump
                          : step.kind == xref::Call ? Flow::Call
                                                    : Flow::Conditional;
                set_flow_target(op,step.displacement,image);
            }
            return op;
        }
    }
    ZydisDecodedInstruction ins;
    const auto status=ZydisDecoderDecodeInstruction(&intel_decoder().decoder,nullptr,bytes.data(),bytes.size(),&ins);
    if (!ZYAN_SUCCESS(status)) {
        const auto ext=decode_apx(bytes);
        op.length=ext.length;
        if (ext.transfer==ApxInstruction::Transfer::Call) op.flow=Flow::Call;
        else if (ext.transfer==ApxInstruction::Transfer::Jump) op.flow=Flow::IndirectJump;
        else if (ext.transfer==ApxInstruction::Transfer::AbsoluteJump) {
            op.flow=Flow::Jump;
            op.target=image.from_va(ext.absolute_target).value_or(missing);
        }
        if (listing) {
            if (op.length) listing->apx=true;
            else if (bytes.empty() || status==ZYDIS_STATUS_NO_MORE_DATA) listing->truncated=true;
            else listing->malformed=true;
        }
        return op;
    }
    return decoded_flow(image,ip,ins);
}

class Predecoder {
    gpu::Buffer bytes, forms, descriptors;
    gpu::Buffer ranges, marks, stack, pages;
    bool upload(gpu::Device &d, std::vector<std::uint8_t> &input) {
        const auto size = input.size();
        if (!size)
            return {};
        if (!forms.value) {
            using F = xref::detail::Form;
            static_assert(unsigned(F::One) == 1 && unsigned(F::Call32) == 10 && unsigned(F::Nop) == 19);
            std::array<std::uint8_t, 512> table;
            for (unsigned i = 0; i < 256; ++i) {
                table[i] = static_cast<std::uint8_t>(xref::detail::forms[i]);
                table[256 + i] = static_cast<std::uint8_t>(xref::detail::escaped_forms[i]);
            }
            if (!d.reserve(forms, table.size(), CL_MEM_READ_ONLY) || !d.write(forms, table.data(), table.size())) {
                forms.reset();
                return {};
            }
        }
        input.resize(size + 15);
        return d.reserve(bytes, input.size(), CL_MEM_READ_ONLY) && d.write(bytes, input.data(), input.size());
    }

public:
    using Range = std::array<cl_uint, 4>;
    // The device already marks every reachable instruction. Keep its lengths in
    // file order so later pages can seek directly without another traversal.
    template<class VerifyCalls>
    bool page_batch(gpu::Device &d, std::vector<std::uint8_t> &input, std::span<const Range> functions,
                    std::vector<cl_uint> &counts, std::vector<std::uint8_t> &lengths,VerifyCalls verify) {
        const auto n = input.size(), aligned = (n + 3) & ~std::size_t(3);
        counts.resize(functions.size());
        if (!upload(d, input) || !d.reserve(ranges, functions.size_bytes(), CL_MEM_READ_ONLY) ||
            !d.write(ranges, functions.data(), functions.size_bytes()) ||
            !d.reserve(marks, aligned, CL_MEM_READ_WRITE) || !d.fill(marks, 0, aligned) ||
            !d.reserve(stack, n * sizeof(cl_uint), CL_MEM_READ_WRITE) ||
            !d.reserve(pages, counts.size() * sizeof(cl_uint), CL_MEM_WRITE_ONLY) ||
            !d.run(gpu::Task::Pages, functions.size(), bytes.value, forms.value, ranges.value, marks.value, stack.value,
                   pages.value) || !d.read(pages, counts.data(), counts.size() * sizeof(cl_uint))) {
            counts.clear();
            return false;
        }
        auto complete = std::count_if(counts.begin(), counts.end(), [](auto count) { return count != 0; });
        if (complete) {
            lengths.resize(n);
            if (!d.read(marks, lengths.data(), n)) {
                counts.clear();
                return false;
            }
            constexpr cl_uint check_calls=1u<<31;
            for (std::size_t i=0;i<counts.size();++i) {
                if (!(counts[i]&check_calls)) continue;
                counts[i]&=~check_calls;
                if (!verify(i,std::span(lengths).subspan(functions[i][0],functions[i][1]))) {
                    counts[i]=0;
                    --complete;
                }
            }
            d.completed_pages += complete;
        }
        return true;
    }
    bool run(gpu::Device &d, std::vector<std::uint8_t> &input, std::vector<std::uint8_t> &result) {
        const auto size = input.size();
        result.resize(size);
        if (!upload(d, input) || !d.reserve(descriptors, size, CL_MEM_WRITE_ONLY) ||
            !d.run(gpu::Task::Decode, size, bytes.value, forms.value, descriptors.value, static_cast<cl_uint>(size)) ||
            !d.read(descriptors, result.data(), size)) {
            result.clear();
            return false;
        }
        return true;
    }
};

class Occupied {
    struct Bits {
        std::uint64_t occupied, starts;
    };
    std::vector<Bits> dense;
    std::unordered_map<unsigned, Bits> sparse;
    unsigned cached_id = missing;
    Bits *cached = nullptr;
    Bits &bits(unsigned id) {
        if (!dense.empty())
            return dense[id];
        if (id != cached_id) {
            cached = &sparse[id];
            cached_id = id;
        }
        return *cached;
    }

public:
    explicit Occupied(std::size_t size) {
        if (size <= (8u << 20))
            dense.resize((size + 63) / 64 + 1);
    }
    unsigned status(unsigned at) {
        const auto &word = bits(at / 64);
        const auto bit = UINT64_C(1) << (at % 64);
        return !(word.occupied & bit) ? 0 : (word.starts & bit) ? 1 : 2;
    }
    bool insert(unsigned at, unsigned len) {
        auto &word = bits(at / 64);
        const unsigned shift = at % 64;
        const auto mask = (UINT64_C(1) << len) - 1;
        const auto low = mask << shift;
        if (word.occupied & low)
            return false;
        if (shift + len > 64) {
            const auto high = mask >> (64 - shift);
            auto &next = bits(at / 64 + 1);
            if (next.occupied & high)
                return false;
            next.occupied |= high;
        }
        word.occupied |= low;
        word.starts |= UINT64_C(1) << shift;
        return true;
    }
    // Rank already-verified instruction starts to restore address order in
    // two linear passes. Chained pieces or sparse extents use the ordinary
    // ordering path, since a local bitmap does not cover all their rows.
    bool order(std::vector<Op> &ops, std::uint32_t base) const {
        if (dense.empty() || ops.size() < 1024 || dense.size() > ops.size()) return false;
        std::vector<std::uint32_t> rank(dense.size());
        std::uint32_t count = 0;
        for (std::size_t i=0; i<dense.size(); ++i) {
            rank[i]=count;
            count+=std::popcount(dense[i].starts);
        }
        if (count!=ops.size()) return false;
        std::vector<Op> sorted(count);
        for (const auto &op : ops) {
            const auto at=op.ip-base, word=at/64;
            const auto before=(UINT64_C(1) << (at%64))-1;
            sorted[rank[word]+std::popcount(dense[word].starts & before)]=op;
        }
        ops=std::move(sorted);
        return true;
    }
};

using Code=FlowListing;
std::span<const std::uint8_t> extent(const Image &image, FlowRange r, unsigned inferred_limit) {
    auto bytes = image.at(r.start, true);
    const auto count = r.end ? *r.end - r.start :
        image.inferred_length(r.start,std::min<std::size_t>(inferred_limit,bytes.size()));
    return bytes.first(std::min<std::size_t>(bytes.size(), count));
}
// Only the descriptive PE pass needs the list of nested protected
// ranges. The regular graph and peer ABI checks never inherit new
// predecessors from this walk. A remote span must already have been
// admitted by FunctionRegions on a real control-flow edge.
struct SplitLandingPads {
    struct Row {
        ExceptionPaths sites;
        CFGProtectedCalls calls;
    };
    std::unordered_map<std::uint32_t,Row> rows;
    std::size_t left=split_landing_budget;
    bool incomplete=false;

    Row &row(const Image &image,FunctionRegions::Span span) {
        auto [pos,inserted]=rows.try_emplace(span.first);
        auto &row=pos->second;
        if (!inserted) return row;
        const auto cold=image.runtime_piece(span.first);
        if (!cold || cold->entry!=span.first || cold->entry_end!=span.second) return row;
        if (!left) { incomplete=true; return row; }
        auto sites=ExceptionRootScan(image).get(*cold,false);
        if (!sites.gnu_roots || sites.format!="GCC LSDA") return row;
        const auto n=sites.paths.size();
        if (n>=left) { left=0; incomplete=true; return row; }
        left-=n+1;
        row.sites=std::move(sites);
        row.calls=CFGProtectedCalls(row.sites);
        incomplete|=row.calls.invalid;
        return row;
    }
    void append(ExceptionPaths &out) {
        out.split_incomplete=incomplete;
        const auto prior=out.paths.size();
        for (auto &[pc,row]:rows) {
            for (std::size_t i=0;i<row.calls.active.size();++i) if (row.calls.active[i]) {
                out.paths.push_back(std::move(row.sites.paths[i]));
                out.cleanup_only&=row.sites.cleanup_only;
            }
        }
        if (out.paths.size()!=prior)
            std::ranges::sort(out.paths,{},&ExceptionPaths::Path::begin);
    }
};
Code discover(const Image &image, FlowRange r, std::span<const std::uint8_t> bytes, std::span<const std::uint8_t> hints,
              std::size_t budget, bool contiguous, bool recover_switches = true, bool listing_only = false,
              TransferView view=TransferView::Full,const ExceptionPaths *cleanups=nullptr,
              std::span<const std::uint32_t> entries={},SplitLandingPads *split=nullptr,
              std::optional<unsigned> input_tables={},LocalBody input_kind=LocalBody::Direct,
              const SwitchInput *audit=nullptr) {
    Code code;
    if (bytes.empty())
        return code;
    code.ops.reserve(std::min({bytes.size() / 3 + 1, budget, std::size_t(32768)}));
    Occupied visited(bytes.size());
    Occupied remote(UINT32_MAX);
    const auto initial_budget=budget;
    FunctionRegions regions{image,{r.start,r.start+static_cast<std::uint32_t>(bytes.size())},r.end.has_value()};
    NoReturnCalls exit_calls(image);
    CFGProtectedCalls primary;
    if (cleanups) primary=CFGProtectedCalls(*cleanups);
    std::vector<std::uint32_t> todo(entries.begin(),entries.end());
    // The transfer resolver uses call_entries as barriers to register
    // propagation. Every landing pad is an independent entry there too.
    if (!entries.empty()) code.call_entries=todo;
    todo.push_back(r.start);
    code.labels=todo;
    auto issue = [&](const char *s) {
        note_incomplete(code.partial,s);
    };
    bool ordered = true;
    auto &overlap=code.overlapping;
    std::vector<std::uint32_t> overlaps;
    const auto conflict=[&](Occupied &marks,std::uint32_t ip,unsigned at,unsigned length) {
        overlap=true;
        issue("overlapping instruction streams");
        if (!recover_switches) return;
        // Preserve both sides of the collision. An incoming edge can
        // enter an existing instruction, or a newly decoded instruction
        // can straddle several already known instruction starts.
        overlaps.push_back(ip);
        if (!length) {
            for (unsigned back=1;back<=at && back<ZYDIS_MAX_INSTRUCTION_LENGTH;++back) {
                if (marks.status(at-back)!=1) continue;
                overlaps.push_back(ip-back);
                break;
            }
        } else {
            for (unsigned offset=1;offset<length;++offset)
                if (marks.status(at+offset)==1) overlaps.push_back(ip+offset);
        }
    };
    auto order = [&] {
        if (!ordered && !visited.order(code.ops, r.start))
            std::sort(code.ops.begin(),code.ops.end(),[](const auto &a,const auto &b){return a.ip<b.ip;});
        ordered=true;
    };
    bool indirect=false, reached_entry=false;
    std::size_t proof_work=0;
    std::size_t first_walk=0;
    SwitchFacts facts(audit ? SwitchFacts::Scope::Scratch : SwitchFacts::Scope::Function);
    facts.input=audit;
    std::vector<std::uint32_t> deferred;
    auto resolve_switch = [&](std::uint32_t jump) {
        if (input_tables && code.switches.size()>=*input_tables) return false;
        const auto span=regions.locate(jump);
        const bool local=span==regions.initial;
        if (audit && (!local || !audit->work)) return false;
        const bool nested=input_kind==LocalBody::Nested;
        const auto projection=nested ? SwitchView::Destinations : SwitchView::Inputs;
        auto table=switch_at(image,jump,span.first,span.second,[&](auto ip) {
            for (unsigned n=1;n<=std::min(ip-span.first,15u);++n) {
                const auto status=local ? visited.status(ip-r.start-n) : remote.status(ip-n);
                if (status==1) return n;
                if (input_tables && !status) break;
            }
            return 0u;
        },input_tables ? projection : SwitchView::Cases,&code.switches,
            local && !input_tables ? &facts : nullptr);
        if (!table || (audit && !input_switch_local(*table,span.first,span.second,false))) return false;
        if (input_tables) {
            if (!input_switch_local(*table,span.first,span.second,nested) || table->distinct_targets>budget)
                return false;
        } else if (!table->roots_only) facts.adding(*table);
        table->each_transfer([&](auto target,unsigned) {
            code.labels.push_back(target);
            todo.push_back(target);
        });
        // Keep provisional roots out of the switch graph. They are
        // independent entries for data flow. The indirect transfer
        // retains its original conditional selector queries.
        if (table->roots_only) {
            auto &entries=code.call_entries;
            entries.insert(entries.end(),table->targets.begin(),table->targets.end());
        } else code.switches.emplace(jump,std::move(*table));
        return true;
    };
    // A short must-proof needs evidence on both sides of each fork.
    // Interleave pending successors by instruction. Either arm can
    // contain a long linear tail before its next transfer.
    const bool branches=input_kind==LocalBody::Branches;
    std::size_t head=0;
    while (!todo.empty()) {
        auto ip=branches ? todo[head++] : todo.back();
        if (!branches) todo.pop_back();
        else if (head==todo.size()) {
            todo.clear();
            head=0;
        }
        const auto span = regions.locate(ip,true);
        const bool local = span == regions.initial;
        if (split && !local && span.second) budget=split_landing_budget;
        auto &marks = local ? visited : remote;
        while (ip >= span.first && ip < span.second) {
            const auto at = local ? ip - r.start : ip;
            const auto occupied = marks.status(at);
            if (occupied) {
                if (occupied == 2) conflict(marks,ip,at,0);
                break;
            }
            if (code.ops.size() == budget || (audit && !audit->take())) {
                if (!code.partial.empty()) code.partial+=", ";
                code.partial+=budget==4096 ? "4096-instruction budget" :
                    "control-flow instruction budget ("+std::to_string(budget)+")";
                code.resume=ip;
                todo.clear();
                break;
            }
            auto window = local && contiguous ? bytes.subspan(at) : image.at(ip, true);
            window = window.first(std::min<std::size_t>(window.size(), span.second - ip));
            auto op = decode(image, ip, window, local && at < hints.size() && hints.size() - at >= 15 ? int(hints[at]) : -1,
                             &code);
            if (!op.length) {
                issue("invalid or truncated instruction");
                break;
            }
            if (!marks.insert(at, op.length)) {
                conflict(marks,ip,at,op.length);
                break;
            }
            if (op.flow==Flow::Call && (!input_tables || cleanups)) {
                if (!input_tables)
                    op.no_return=exit_calls.stops(op.ip,op.target==missing ? std::nullopt : std::optional{op.target});
                if (audit && ((op.target>r.start && op.target<regions.initial.second) ||
                              (audit->gpr<16 && op.target==missing && !op.no_return))) {
                    issue("unknown call entry");
                    break;
                }
                if (cleanups) {
                    auto *row=split && !local ? &split->row(image,span) : nullptr;
                    auto &calls=row ? row->calls : primary;
                    if (auto target=calls.activate(ip,std::uint64_t(ip)+op.length)) {
                        if (input_tables && (target<span.first || target>=span.second)) calls.partial=true;
                        else {
                            code.labels.push_back(target);
                            todo.push_back(target);
                        }
                    }
                    if (calls.invalid || calls.partial) {
                        issue("partial protected call");
                        if (split) split->incomplete=true;
                    }
                }
            }
            if (!code.ops.empty() && code.ops.back().ip > op.ip)
                ordered = false;
            code.ops.push_back(op);
            if (op.flow==Flow::Call && input_kind==LocalBody::Leaf) {
                issue("nested call in local leaf");
                order();
                std::ranges::sort(code.labels);
                return code;
            }
            if (op.flow==Flow::IndirectJump || (op.flow==Flow::Call && op.target==missing)) indirect=true;
            if (op.target != missing && ((op.target >= span.first && op.target < span.second) ||
                (op.flow != Flow::Call && !input_tables && regions.locate(op.target,true).second))) {
                if (!input_tables || op.flow!=Flow::Call) code.labels.push_back(op.target);
                if (op.flow != Flow::Call && (r.end || at || op.flow != Flow::Jump))
                    todo.push_back(op.target);
            } else if (op.flow == Flow::IndirectJump) {
                if (recover_switches) {
                    // Input proofs finish all ordinary successors before
                    // allowing a table to spend the remaining budget.
                    if (input_tables || !resolve_switch(op.ip)) deferred.push_back(op.ip);
                } else issue("unresolved indirect jump");
            }
            if (op.interrupt)
                issue("interrupt transfer");
            if (op.stops())
                break;
            ip += op.length;
            if (branches && !todo.empty() && ip<span.second) {
                todo.push_back(ip);
                break;
            }
            if (ip == span.second) {
                if (!input_tables && regions.locate(ip).second) todo.push_back(ip);
                else if (regions.ends_at_entry()) {
                    issue("fall-through reaches another function entry");
                    reached_entry=true;
                } else issue("extent ends at fall-through");
            }
        }
        // Up to the first retry the CPU peer walk takes exactly the
        // same edges. Afterwards the budget can change switch retries
        // and the edges-only view can supply different transfer facts.
        if (todo.empty() && !first_walk) first_walk=code.ops.size();
        if (todo.empty() && code.ops.size()<budget && !deferred.empty()) std::erase_if(deferred,resolve_switch);
        // An input audit admits only validated physical tables. Inferred
        // transfers and provisional roots cannot complete its graph.
        if (todo.empty() && audit && !deferred.empty()) issue("unresolved indirect jump");
        if (todo.empty() && indirect && recover_switches && !input_tables && !audit && !overlap && !code.resume) {
            order();
            if (proof_work>=std::max<std::size_t>(32768,2*budget)) {
                issue("indirect control-flow work limit");
                break;
            }
            proof_work+=code.ops.size();
            const auto summary=function_transfer_notes(image,regions,code.ops,code.switches,code.jumps,code.transfers,todo,
                                                        &code.byte_tables,&code.conditional_tables,&code.call_entries,view);
            code.labels.insert(code.labels.end(),todo.begin(),todo.end());
            if (todo.empty() && !summary.complete) {
                issue("unresolved indirect jump");
                if (r.end) {
                    code.conditional_jump=summary.conditional_jump;
                    code.abi_edges=summary.abi_edges && entries.empty();
                }
            }
        }
    }
    order();
    if (input_tables) {
        std::ranges::sort(code.labels);
        return code;
    }
    if (audit && (overlap || !code.partial.empty())) return code;
    if ((!code.switches.empty() || !code.jumps.empty()) && overlap) {
        std::sort(overlaps.begin(),overlaps.end());
        overlaps.erase(std::unique(overlaps.begin(),overlaps.end()),overlaps.end());
        if (!code.jumps.empty() || !keep_closed_dispatch(image,code.switches,code.ops,overlaps)) {
            if (split) *split=SplitLandingPads{};
            return discover(image,r,bytes,hints,initial_budget,contiguous,false,listing_only,view,cleanups,entries,split);
        }
    }
    if (!entries.empty())
        std::erase_if(code.call_entries,[&](auto ip){return std::binary_search(entries.begin(),entries.end(),ip);});
    code.labels.insert(code.labels.end(),code.call_entries.begin(),code.call_entries.end());
    const bool discovered=code.partial.empty();
    if (!code.switches.empty()) {
        for (const auto dest : code.labels) note_switch_entry(code.switches,dest);
        for (const auto dest : code.call_entries) note_switch_entry(code.switches,dest,true);
        for (const auto &[ip,table] : code.switches)
            for (auto target:table.other_local) note_switch_entry(code.switches,target);
        const auto first=r.end && std::ranges::binary_search(code.ops,r.start,{},&Op::ip)
            ? r.start : code.ops.front().ip;
        code.switch_limited=switch_coverage(image,code.switches,code.partial,first,code.ops.back().ip,{},audit) &&
                            image.is_elf();
    }
    // A fall-through at the inferred boundary must not stop discovery of
    // other edges or replace a continuation inside the instruction budget.
    if (reached_entry && !code.resume) code.resume=regions.initial.second;
    if (!listing_only || (r.end && image.is_elf())) std::sort(code.labels.begin(),code.labels.end());
    if (r.end && image.is_elf()) mark_closed_joins(image,r.start,code,discovered);
    if (listing_only) {
        // The packed assembly cache retains transfer notes, not the table.
        for (const auto &[ip,table]:code.switches)
            if (table.pointer_slots) table.append_pointer_targets(code.transfers[ip].text);
        return code;
    }
    if (code.ops.size()>4096) {
        if (first_walk>peer_instruction_limit && !code.switches.empty() && recover_switches &&
            view==TransferView::Full && !cleanups && entries.empty() && hints.empty() &&
            !overlap && !code.apx && !code.resume && code.partial.empty())
            remember_peer_overflow(image,r);
        for (auto it=code.labels.begin(); it!=code.labels.end();) {
            const auto first=it;
            do { ++it; } while (it!=code.labels.end() && *it==*first);
            code.incoming.push_back(static_cast<std::uint32_t>(it-first)-(*first==r.start));
        }
    }
    code.labels.erase(std::unique(code.labels.begin(), code.labels.end()), code.labels.end());
    if (!code.incoming.empty()) {
        for (const auto &[ip,table]:code.switches)
            for (const auto &dest:table.aliases) {
                const auto label=std::lower_bound(code.labels.begin(),code.labels.end(),dest.ip);
                code.incoming[label-code.labels.begin()]+=dest.count-1;
            }
    }
    return code;
}
std::optional<std::uint32_t> direct(const Op &op) {
    return op.target == missing ? std::nullopt : std::optional{op.target};
}
template<class Visit>
NativeAnswer assembly_page(const Image &image, unsigned limit, unsigned skip, std::size_t count,
                           const std::string &partial, const TransferNotes &transfers,
                           std::optional<std::uint32_t> resume, Visit visit) {
    NativeAnswer out;
    if (!count) {
        out.error = "could not decode function entry";
        return out;
    }
    out.scope = "assembly";
    out.resume_rva = resume;
    if (!partial.empty())
        out.scope += "; partial: " + partial;
    const auto first = std::min<std::size_t>(skip, count);
    const auto last = first + std::min<std::size_t>(limit, count - first);
    out.limited = last < count;
    out.lines.reserve(last - first);
    if (first < last) visit(first, last, [&](std::uint32_t ip, unsigned length,
            std::optional<std::uint32_t> target,bool no_return,const SwitchTable *table=nullptr) {
        auto text=format_flow_instruction(image,ip,length,target);
        append_transfer(transfers,ip,text);
        if (table) table->append_pointer_targets(text);
        if (no_return) text+=" ; noreturn";
        out.lines.push_back({ip,std::move(text)});
    });
    return out;
}
template<class Listing>
NativeAnswer assembly_page(const Image &image, const Listing &code, unsigned limit, unsigned skip) {
    auto result=assembly_page(image,limit,skip,code.ops.size(),code.partial,code.transfers,code.resume,[&](auto first, auto last, auto emit) {
        for (auto i=first; i<last; ++i) {
            const auto &op=code.ops[i];
            const SwitchTable *table=nullptr;
            if constexpr (requires { code.switches; }) {
                if (op.flow==Flow::IndirectJump) {
                    const auto t=code.switches.find(op.ip);
                    if (t!=code.switches.end()) table=&t->second;
                }
            }
            emit(op.ip,op.length,direct(op),op.no_return && op.flow==Flow::Call,table);
        }
    });
    append_conditional_jump(result.scope,code.conditional_jump);
    append_return_gap(result.scope,image,code.ops);
    return result;
}
AssemblyListing device_listing(FlowRange range, std::span<const std::uint8_t> marks, unsigned count) {
    AssemblyListing listing;
    listing.ops.reserve(count);
    for (std::size_t at = 0; at < marks.size() && listing.ops.size() < count;) {
        const auto length = static_cast<std::uint8_t>(marks[at] & 15);
        if (length) listing.ops.push_back({range.start + static_cast<std::uint32_t>(at), missing, length});
        at += length ? length : 1;
    }
    return listing;
}

std::uint64_t range_key(FlowRange r) {
    return (std::uint64_t(r.start) << 32) | r.end.value_or(0);
}

// A cached assembly page needs exact boundaries and exceptional transfer
// notes. The visible instruction already supplies its own direct target.
// Runs start again at every discontinuity, including chained unwind pieces.
struct CachedAssembly {
    static constexpr unsigned run_length = 128;
    static constexpr std::uint32_t uniform = UINT32_C(1) << 31;
    struct Run { std::uint32_t row, ip, lengths; };
    std::uint32_t count;
    std::vector<Run> runs;
    std::vector<std::uint8_t> lengths;
    TransferNotes transfers;
    std::string partial;
    std::optional<std::uint32_t> resume;

    explicit CachedAssembly(AssemblyListing &&listing)
        : count(static_cast<std::uint32_t>(listing.ops.size())),
          transfers(std::move(listing.transfers)), partial(std::move(listing.partial)), resume(listing.resume) {
        append_conditional_jump(partial,listing.conditional_jump);
        std::array<std::uint8_t, run_length/2> packed;
        std::array<std::uint32_t, 4> recent{missing,missing,missing,missing};
        unsigned hand = 0;
        runs.reserve((count + run_length - 1) / run_length);
        for (std::uint32_t first=0; first<count;) {
            const auto &head=listing.ops[first];
            bool same=true;
            unsigned n=0;
            auto ip=head.ip;
            do {
                const auto &op=listing.ops[first+n];
                if (op.no_return && op.flow==Flow::Call) transfers[op.ip].text+=" ; noreturn";
                const auto len=op.length;
                same &= len==head.length;
                if (n & 1) packed[n/2] |= static_cast<std::uint8_t>(len << 4);
                else packed[n/2] = len;
                ip+=len;
                ++n;
            } while (n<run_length && first+n<count && listing.ops[first+n].ip==ip);
            std::uint32_t descriptor=uniform | head.length;
            if (!same) {
                descriptor=missing;
                if (n==run_length) {
                    for (const auto prior : recent)
                        if (prior!=missing && std::memcmp(lengths.data()+prior,packed.data(),packed.size())==0) {
                            descriptor=prior;
                            break;
                        }
                }
                if (descriptor==missing) {
                    descriptor=static_cast<std::uint32_t>(lengths.size());
                    lengths.insert(lengths.end(),packed.begin(),packed.begin()+(n+1)/2);
                    if (n==run_length) recent[hand++ % recent.size()]=descriptor;
                }
            }
            runs.push_back({first,head.ip,descriptor});
            first+=n;
        }
    }
    unsigned length(const Run &run, std::size_t offset) const {
        if (run.lengths & uniform) return run.lengths & 15;
        const auto pair=lengths[run.lengths+offset/2];
        return (pair >> ((offset & 1)*4)) & 15;
    }
    NativeAnswer page(const Image &image,unsigned limit,unsigned skip) const {
        return assembly_page(image,limit,skip,count,partial,transfers,resume,[&](auto first, auto last, auto emit) {
            auto next=std::upper_bound(runs.begin(),runs.end(),first,[](auto row,const Run &run){return row<run.row;});
            auto run=std::prev(next);
            auto ip=run->ip;
            const auto prefix=first-run->row;
            if (run->lengths & uniform) ip+=static_cast<std::uint32_t>(prefix)*(run->lengths & 15);
            else for (std::size_t j=0;j<prefix;++j) ip+=length(*run,j);
            for (auto row=first; row<last; ++row) {
                if (next!=runs.end() && next->row==row) {
                    run=next++;
                    ip=run->ip;
                }
                const auto size=length(*run,row-run->row);
                emit(ip,size,std::nullopt,false);
                ip+=size;
            }
        });
    }
};

// A batch holds immutable listings while its CPU workers format pages. Other
// workers may evict those ranges from the session without invalidating a page.
class BatchListings {
    using Listing = std::shared_ptr<const CachedAssembly>;
    struct Entry { std::uint64_t key; std::size_t bytes; Listing listing; };
    std::list<Entry> recent;
    std::unordered_map<std::uint64_t, std::list<Entry>::iterator> by_range;
    std::mutex mutex;
    std::size_t used = 0;
    static constexpr std::size_t budget = 64u << 20;
public:
    Listing find(FlowRange range) {
        std::lock_guard lock(mutex);
        const auto it = by_range.find(range_key(range));
        if (it == by_range.end()) return {};
        recent.splice(recent.begin(), recent, it->second);
        return it->second->listing;
    }
    void remember(FlowRange range, AssemblyListing listing) {
        auto saved = std::make_shared<CachedAssembly>(std::move(listing));
        auto bytes = sizeof(Entry) + sizeof(CachedAssembly) + saved->runs.capacity()*sizeof(CachedAssembly::Run) +
                     saved->lengths.capacity() + saved->partial.capacity();
        for (const auto &[ip, note] : saved->transfers)
            bytes += sizeof(TransferNotes::value_type) + 4 * sizeof(void *) + note.storage_bytes();
        if (bytes > budget) return;
        const auto id = range_key(range);
        std::lock_guard lock(mutex);
        if (by_range.contains(id)) return;
        while (recent.size() >= 4096 || used + bytes > budget) {
            const auto &last = recent.back();
            used -= last.bytes;
            by_range.erase(last.key);
            recent.pop_back();
        }
        recent.push_front({id, bytes, std::move(saved)});
        by_range.emplace(id, recent.begin());
        used += bytes;
    }
};

struct Choice {
    unsigned distance, block;
    bool taken, direct_entry, before_retest = false, table_entry = false;
};
struct GuardResult {
    unsigned target = missing;
    std::size_t sorted = 0;
    std::vector<Choice> choices;
    // Sorted by dispatch block, then destination RVA. Store one entry
    // per distinct arm, expanding aliases only for visible rows.
    std::vector<std::pair<unsigned,std::uint32_t>> arms;

    void order_through(std::size_t last) {
        if (last<=sorted) return;
        auto later=[](const Choice &a,const Choice &b) {
            if (a.distance!=b.distance) return a.distance>b.distance;
            if (a.table_entry!=b.table_entry) return b.table_entry;
            return a.block>b.block;
        };
        // Linear chains already arrive in reverse distance order. For a
        // general graph keep the unconsumed part as a reverse min-heap.
        // Popping appends to a stable prefix, so backtracking is free.
        if (!sorted) {
            if (std::is_sorted(choices.begin(),choices.end(),later)) {
                std::reverse(choices.begin(),choices.end());
                sorted=choices.size();
                return;
            }
            if (std::is_sorted(choices.rbegin(),choices.rend(),later)) {
                sorted=choices.size();
                return;
            }
            std::make_heap(choices.rbegin(),choices.rend(),later);
        }
        while (sorted<last) {
            std::pop_heap(choices.rbegin(),choices.rend()-sorted,later);
            ++sorted;
        }
    }
};
// Per-view scratch only. The immutable topology can outlive the full body
// and can be used by the scalar and origin views at the same time.
struct FlowAnalysis {
    const Code &code;
    OriginCache &origin;
    std::shared_ptr<const FunctionCFG> cfg;
    OriginScan scan() const {
        OriginScan query(origin);
        query.context.graph=cfg.get();
        query.caller_cfg=cfg.get();
        return query;
    }
    std::optional<bool> padded_exit;
    mutable std::vector<BaseRelation> frame_relations;
    std::vector<unsigned> distances;
    gpu::Buffer gpu_offsets, gpu_parents, depth, front, next, count, gpu_branches, gpu_choices;
    std::array<GuardResult, 4> recent;
    unsigned next_result = 0;
    bool uploaded = false;

    FlowAnalysis(const Code &c,OriginCache &cache,std::shared_ptr<const FunctionCFG> plan)
        : code(c),origin(cache),cfg(std::move(plan)) {}

    std::size_t storage_bytes() const {
        auto size=sizeof(FlowAnalysis)+cfg->storage_bytes()+frame_relations.capacity()*sizeof(BaseRelation)+
                  distances.capacity()*sizeof(unsigned);
        if (cfg->exceptions) size+=cfg->exceptions->storage_bytes();
        for (const auto &result:recent)
            size+=result.choices.capacity()*sizeof(Choice)+result.arms.capacity()*sizeof(result.arms.front());
        return size+gpu_offsets.size+gpu_parents.size+depth.size+front.size+next.size+count.size+
               gpu_branches.size+gpu_choices.size;
    }
    bool device_result(gpu::Device &d, unsigned target, GuardResult &result) {
        // Each conditional edge can produce at most one row.
        const auto capacity = static_cast<cl_uint>(cfg->branches.size());
        if (!capacity) return true;
        if (!gpu_branches.value) {
            const auto n = cfg->branches.size() * sizeof(cfg->branches.front());
            if (!d.reserve(gpu_branches, n, CL_MEM_READ_ONLY) || !d.write(gpu_branches, cfg->branches.data(), n)) {
                gpu_branches.reset();
                return false;
            }
        }
        cl_uint total;
        if (!d.reserve(gpu_choices, 4 + 8 * size_t(capacity), CL_MEM_READ_WRITE) || !d.fill(gpu_choices, 0, 4) ||
            !d.run(gpu::Task::Guards, capacity, gpu_branches.value, depth.value, target, gpu_choices.value, capacity) ||
            !d.read(gpu_choices, &total, 4) || total > capacity)
            return false;
        std::vector<std::array<cl_uint, 2>> rows(total);
        if (total && !d.read(gpu_choices, rows.data(), 8 * total, 4))
            return false;
        for (auto r : rows)
            result.choices.push_back({r[0], r[1] >> 2, bool(r[1] & 1), bool(r[1] & 2)});
        return true;
    }
    static constexpr unsigned frontier_width = 128;
    bool gpu_bfs(gpu::Device &d, unsigned target, GuardResult &result, std::span<const unsigned> seeds = {},
                 cl_uint level = 0) {
        const auto bytes = cfg->blocks.size() * sizeof(cl_uint);
        if (!uploaded) {
            if (!d.reserve(gpu_offsets, cfg->offsets.size() * 4, CL_MEM_READ_ONLY) ||
                !d.write(gpu_offsets, cfg->offsets.data(), cfg->offsets.size() * 4) ||
                !d.reserve(gpu_parents, cfg->parents.size() * 4, CL_MEM_READ_ONLY) ||
                !d.write(gpu_parents, cfg->parents.data(), cfg->parents.size() * 4) ||
                !d.reserve(depth, bytes, CL_MEM_READ_WRITE) || !d.reserve(front, bytes, CL_MEM_READ_WRITE) ||
                !d.reserve(next, bytes, CL_MEM_READ_WRITE) || !d.reserve(count, 8, CL_MEM_READ_WRITE))
                return false;
            uploaded = true;
        }
        cl_uint size = seeds.empty() ? 1 : static_cast<cl_uint>(seeds.size());
        if (!seeds.empty()) {
            if (!d.write(depth, distances.data(), bytes) || !d.write(front, seeds.data(), seeds.size_bytes()))
                return false;
        } else if (!d.fill(depth, missing, bytes) || !d.write(depth, &level, 4, target * sizeof(cl_uint)) ||
                   !d.write(front, &target, 4))
            return false;
        while (size) {
            if (level && size < frontier_width) {
                // One workgroup can advance up to 64 narrow levels per dispatch.
                cl_uint state[2];
                if (!d.run(gpu::Task::Tail, frontier_width, gpu_offsets.value, gpu_parents.value, depth.value, front.value,
                           next.value, count.value, size, level) || !d.read(count, state, sizeof(state)))
                    return false;
                size = state[0];
                // A complete group of narrow levels still has too little
                // independent work. Resume at the exact frontier on the host.
                if (size && size < frontier_width && state[1] - level == 64) {
                    std::vector<unsigned> tail(size);
                    distances.resize(cfg->blocks.size());
                    if (!d.read(depth, distances.data(), bytes) || !d.read(next, tail.data(), size * sizeof(unsigned)))
                        return false;
                    cpu_bfs(tail);
                    return d.write(depth, distances.data(), bytes) && device_result(d, target, result);
                }
                level = state[1];
            } else {
                const cl_uint shift = size >= 256 ? 0u : 5u;
                if (!d.fill(count, 0, 4) ||
                    !d.run(gpu::Task::Reverse, std::size_t(size) << shift, gpu_offsets.value, gpu_parents.value,
                           depth.value, front.value, next.value, count.value, ++level, shift) ||
                    !d.read(count, &size, 4))
                    return false;
            }
            if (size > cfg->blocks.size())
                return false;
            std::swap(front, next);
        }
        return device_result(d, target, result);
    }
    void expand(unsigned v, std::vector<unsigned> &queue) {
        for (auto i = cfg->offsets[v]; i < cfg->offsets[v + 1]; ++i) {
            const auto p = cfg->parents[i];
            if (distances[p] != missing)
                continue;
            distances[p] = distances[v] + 1;
            queue.push_back(p);
        }
    }
    void cpu_bfs(std::vector<unsigned> &queue) {
        for (std::size_t i = 0; i < queue.size(); ++i)
            expand(queue[i], queue);
    }
    void cpu_distances(unsigned target) {
        distances.assign(cfg->blocks.size(), missing);
        distances[target] = 0;
        std::vector<unsigned> queue{target};
        cpu_bfs(queue);
    }
    // Keep serial predecessor chains on the host. Once an entire breadth
    // level can fill a workgroup, transfer its exact distances and frontier.
    // Forced mode also runs the branch selection on a wholly serial graph.
    gpu::Device *find_choices(unsigned target, GpuMode mode, GuardResult &result) {
        auto *device = gpu::Device::get(mode, false);
        if (mode == GpuMode::On && cfg->blocks.size() <= frontier_width) {
            if (!gpu_bfs(*device, target, result))
                throw std::runtime_error("GPU control-flow traversal failed");
            return device;
        }
        distances.assign(cfg->blocks.size(), missing);
        distances[target] = 0;
        std::vector<unsigned> queue{target};
        for (std::size_t first = 0; first < queue.size();) {
            const auto end = queue.size();
            if (mode != GpuMode::Off && end - first >= frontier_width) {
                if (!device) device = gpu::Device::poll(mode, true);
                if (device) {
                    const auto wave = std::span(queue).subspan(first);
                    if (gpu_bfs(*device, target, result, wave, distances[queue[first]])) return device;
                    if (mode == GpuMode::On) throw std::runtime_error("GPU control-flow traversal failed");
                    cpu_distances(target);
                    device = nullptr;
                    mode = GpuMode::Off;
                    break;
                }
            }
            while (first < end) expand(queue[first++], queue);
        }
        if (mode == GpuMode::On || (mode == GpuMode::Auto && cfg->branches.size() >= frontier_width)) {
            if (!device) device = gpu::Device::get(mode, false);
            const auto bytes = distances.size() * sizeof(unsigned);
            if (device && device->reserve(depth, bytes, CL_MEM_READ_WRITE) &&
                device->write(depth, distances.data(), bytes) && device_result(*device, target, result)) return nullptr;
            if (mode == GpuMode::On) throw std::runtime_error("GPU control-flow selection failed");
        }
        for (const auto &b : cfg->branches) {
            if (b[0] == target) continue;
            const auto td = b[1] == missing ? missing : distances[b[1]];
            const auto fd = b[2] == missing ? missing : distances[b[2]];
            if ((td == missing) != (fd == missing))
                result.choices.push_back({std::min(td, fd), b[0], td != missing, false});
            else if (td != fd && (td == 0 || fd == 0))
                result.choices.push_back({0, b[0], td == 0, true});
        }
        return nullptr;
    }
    void host_distances(gpu::Device &device,unsigned target,GpuMode mode) {
        distances.resize(cfg->blocks.size());
        if (!device.read(depth,distances.data(),distances.size()*sizeof(cl_uint))) {
            if (mode==GpuMode::On) throw std::runtime_error("GPU control-flow distances unavailable");
            cpu_distances(target);
        }
    }
    void table_choices(unsigned target,GuardResult &result,const Dominators *dom) const {
        if (code.switches.empty() || code.overlapping) return;
        for (std::size_t first=0,last;first<cfg->switch_edges.size();first=last) {
            const auto source=cfg->switch_edges[first].first;
            last=first+1;
            while (last<cfg->switch_edges.size() && cfg->switch_edges[last].first==source) ++last;
            if (source==missing || source==target || last-first<2 || distances[source]==missing) continue;
            const auto &op=code.ops[cfg->blocks[source].last];
            if (op.flow!=Flow::IndirectJump) continue;
            const auto ip=op.ip;
            const auto found=code.switches.find(ip);
            if (found==code.switches.end()) continue;
            const auto &table=found->second;
            if (table.possible() || table.prefix || table.roots_only || !table.other_local.empty() ||
                table.distinct_targets!=last-first || code.jumps.contains(ip)) continue;
            const auto begin=result.arms.size();
            unsigned distance=missing;
            bool repeat=false;
            for (auto i=first;i<last;++i) {
                const auto arm=cfg->switch_edges[i].second;
                if (distances[arm]==missing) continue;
                // An arm which must return to this same dispatch before
                // reaching the target belongs to an earlier iteration.
                if (dom && dom->dominates(source,arm)) {repeat=true; continue;}
                distance=std::min(distance,distances[arm]);
                result.arms.emplace_back(source,code.ops[cfg->blocks[arm].first].ip);
            }
            const auto count=result.arms.size()-begin;
            if (!count) continue;
            // At an unconditional join only direct entries distinguish
            // any cases. In a partial graph do not rule out other paths.
            const bool direct=count==last-first || !code.partial.empty();
            if (direct) {
                result.arms.resize(begin);
                if (distance) continue;
                result.arms.emplace_back(source,code.ops[cfg->blocks[target].first].ip);
            }
            result.choices.push_back({distance,source,false,direct,!direct && repeat,distance==0});
        }
    }
    void repeat_choices(unsigned target, GuardResult &result, gpu::Device *device, GpuMode mode) {
        auto successors = [&](unsigned id, const auto &visit) {
            const auto &block = cfg->blocks[id];
            if (block.taken != missing) visit(block.taken);
            if (block.fall != missing && block.fall != block.taken) visit(block.fall);
            if (code.ops[block.last].flow != Flow::IndirectJump || cfg->switch_edges.empty()) return;
            auto it = std::lower_bound(cfg->switch_edges.begin(), cfg->switch_edges.end(), std::pair{id, 0u});
            for (; it != cfg->switch_edges.end() && it->first == id; ++it) visit(it->second);
        };
        const Dominators dom(target, cfg->offsets, cfg->parents, successors);
        if (!code.switches.empty()) {
            if (device) host_distances(*device,target,mode);
            device=nullptr;
            table_choices(target,result,&dom);
        }
        const auto first = result.choices.size();
        for (const auto &b : cfg->branches) {
            const auto branch = b[0], taken = b[1], fall = b[2];
            if (branch == target || taken == missing || fall == missing || taken == fall ||
                taken == target || fall == target || !dom.reachable(taken) || !dom.reachable(fall)) continue;
            const bool repeat_taken = dom.dominates(branch, taken);
            const bool repeat_fall = dom.dominates(branch, fall);
            if (repeat_taken == repeat_fall) continue;
            result.choices.push_back({0, branch, repeat_fall, false, true});
        }
        if (first == result.choices.size()) return;
        if (device) host_distances(*device,target,mode);
        for (auto i = first; i < result.choices.size(); ++i) {
            auto &choice = result.choices[i];
            const auto &b = cfg->blocks[choice.block];
            choice.distance = distances[choice.taken ? b.taken : b.fall];
        }
    }
    GuardResult &reverse(unsigned target, GpuMode mode) {
        for (auto &saved : recent)
            if (saved.target == target)
                return saved;
        auto &result = recent[next_result++ % recent.size()];
        result.target = missing;
        result.sorted = 0;
        result.choices.clear();
        result.arms.clear();
        if ((!cfg->branches.empty() || !code.switches.empty()) && cfg->offsets[target] != cfg->offsets[target + 1]) {
            auto *device = find_choices(target, mode, result);
            if (cfg->may_repeat) repeat_choices(target, result, device, mode);
            else if (!code.switches.empty()) {
                if (device) host_distances(*device,target,mode);
                table_choices(target,result,nullptr);
            }
        }
        result.target = target;
        return result;
    }
};

struct FunctionView {
    FlowRange range;
    Code code;
    std::size_t bytes;
    bool revisited;
    LargeBodyPages::Offsets offsets;
    std::unique_ptr<FlowAnalysis> graph;
    // A complete projection has the same indices as the graph it came
    // from. Do not pin the source or use another query's recent function.
    std::weak_ptr<const FunctionCFG> basis;
    struct CallGroup {
        std::uint32_t index,sites;
        std::array<std::uint32_t,2> other_sites{};
        std::uint32_t terminal=missing;
        bool expanded=false,no_return=false,more_terminal=false;
        std::uint32_t exceptional=0;
        unsigned preview() const { return std::min(sites-exceptional,3u); }
    };
    std::optional<std::vector<Op>> unwind_sites;
    bool unwind_partial=false;
    std::optional<std::vector<CallGroup>> calls;
    bool unknown_tail=false;
    CallbackNotes callbacks;
    CallPredecessors predecessors;
    std::size_t pending_calls=0;
    std::optional<std::vector<NativeLine>> outline,cleanup_calls;
    std::optional<bool> call_exits;

    std::size_t storage_bytes() const {
        return bytes+predecessors.storage_bytes()+(graph ? graph->storage_bytes() : 0)+
            offsets.rows.capacity()*sizeof(offsets.rows.front())+offsets.series.storage_bytes();
    }
};

std::size_t listing_bytes(const Code &code) {
    auto size=sizeof(FunctionView)+code.ops.capacity()*sizeof(Op)+code.partial.capacity()+
              (code.labels.capacity()+code.incoming.capacity()+code.call_entries.capacity())*sizeof(std::uint32_t);
    size+=code.conditional_tables.size()*(sizeof(ConditionalTables::value_type)+4*sizeof(void *));
    for (const auto &[ip,table]:code.conditional_tables)
        size+=table.selected.capacity()*sizeof(decltype(table.selected)::value_type);
    size+=code.byte_tables.size()*(sizeof(ByteTables::value_type)+4*sizeof(void *));
    for (const auto &[ip,note]:code.transfers)
        size+=sizeof(TransferNotes::value_type)+4*sizeof(void *)+note.storage_bytes();
    for (const auto &[ip,targets]:code.jumps)
        size+=sizeof(JumpEdges::value_type)+4*sizeof(void *)+targets.capacity()*sizeof(std::uint32_t);
    for (const auto &[ip,table]:code.switches)
        size+=sizeof(decltype(code.switches)::value_type)+4*sizeof(void *)+table.selector.capacity()+
              (table.targets.capacity()+table.case_pages.capacity()+table.other_local.capacity())*sizeof(std::uint32_t)+
              table.aliases.capacity()*sizeof(SwitchTable::Destination);
    return size;
}

// A compact guard describes the condition for the *selected edge*.
// Restrict this to an adjacent flag producer. If other instructions
// intervene, keep the physical operands at their original use instead.
std::string guard_condition(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops,
                            ZydisMnemonic branch,bool taken) {
    const auto width=ops[0].size;
    if (width!=8 && width!=16 && width!=32 && width!=64) return {};
    // For a relational CMP on two non-literals, the Jcc carries the
    // signedness more compactly than two explicit width conversions.
    if (ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE &&
        ((ins.mnemonic==ZYDIS_MNEMONIC_CMP && branch!=ZYDIS_MNEMONIC_JZ && branch!=ZYDIS_MNEMONIC_JNZ) ||
         (ins.mnemonic==ZYDIS_MNEMONIC_TEST && ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY))) return {};
    const auto operand=[&](const ZydisDecodedOperand &op) -> std::string {
        if (op.size!=width) return {};
        if (op.type==ZYDIS_OPERAND_TYPE_REGISTER) return ZydisRegisterGetString(op.reg.value);
        const auto &m=op.mem;
        if (op.type!=ZYDIS_OPERAND_TYPE_MEMORY || ins.address_width!=64 ||
            m.type!=ZYDIS_MEMOP_TYPE_MEM || (m.segment!=ZYDIS_REGISTER_DS && m.segment!=ZYDIS_REGISTER_SS) ||
            m.base<ZYDIS_REGISTER_RAX || m.base>ZYDIS_REGISTER_R15) return {};
        auto value="mem"+std::to_string(width)+"["+ZydisRegisterGetString(m.base);
        if (m.index!=ZYDIS_REGISTER_NONE) {
            if (m.index<ZYDIS_REGISTER_RAX || m.index>ZYDIS_REGISTER_R15 || !m.scale) return {};
            value+='+';
            value+=ZydisRegisterGetString(m.index);
            if (m.scale>1) value+="*"+std::to_string(m.scale);
        }
        if (m.disp.value>0) value+='+';
        if (m.disp.value) value+=std::to_string(m.disp.value);
        return value+"]";
    };
    auto left=operand(ops[0]);
    if (left.empty()) return {};
    std::optional<std::uint64_t> imm;
    std::string right;
    if (ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
        imm=ops[1].imm.value.u & (UINT64_MAX>>(64-width));
        right=*imm<10 ? std::to_string(*imm) : "0x"+hex_rva(*imm);
    } else {
        right=operand(ops[1]);
        if (right.empty()) return {};
    }
    auto predicate=comparison_condition(ins.mnemonic,branch,width,std::move(left),std::move(right),imm,!taken);
    if (!predicate) return {};
    std::erase(*predicate,' ');
    return std::move(*predicate);
}

void selected_guard(NativeLine &writer,std::string condition,const Op &jump,bool taken) {
    writer.text=std::move(condition)+" @0x"+hex_rva(writer.rva)+
        (taken ? " ->0x" : " else 0x")+hex_rva(jump.target);
}

// Trace a comparison's base at the point of use. Keep the instruction
// addresses so that each step in a pointer chain is independently visible.
void comparison_sources(const Image &image,std::span<const Op> block,NativeLine &writer,
                        const Op &jump,ZydisMnemonic branch,const Choice *compact,bool &predicate,
                        std::uint32_t described) {
    if (block.size()>10) block=block.last(10);
    while (!block.empty() && block.back().ip>writer.rva) block=block.first(block.size()-1);
    if (block.empty() || block.back().ip!=writer.rva || (!compact && block.size()<2)) return;
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    if (!intel_decoder().read(image.at(writer.rva,true),ins,args) || ins.operand_count_visible!=2) return;
    if (compact && writer.rva+ins.length==jump.ip && jump.target!=missing) {
        auto expr=guard_condition(ins,args,branch,compact->taken);
        if (!expr.empty()) {
            selected_guard(writer,std::move(expr),jump,compact->taken);
            predicate=true;
        }
    }
    if (block.size()<2) return;
    const auto root=[](ZydisRegister r){return ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r);};
    if (args[0].type==ZYDIS_OPERAND_TYPE_MEMORY || args[1].type==ZYDIS_OPERAND_TYPE_MEMORY) {
        const auto base=[](const ZydisDecodedOperand &arg) {
            if (arg.type==ZYDIS_OPERAND_TYPE_REGISTER) return arg.reg.value;
            if (arg.type!=ZYDIS_OPERAND_TYPE_MEMORY || arg.mem.index!=ZYDIS_REGISTER_NONE ||
                arg.mem.segment==ZYDIS_REGISTER_FS || arg.mem.segment==ZYDIS_REGISTER_GS) return ZYDIS_REGISTER_NONE;
            return arg.mem.base;
        };
        auto reg=base(args[0].type==ZYDIS_OPERAND_TYPE_MEMORY ? args[0] : args[1]);
        unsigned steps=0;
        for (auto it=block.rbegin()+1;it!=block.rend() && steps<2;++it) {
            if (reg<ZYDIS_REGISTER_RAX || reg>ZYDIS_REGISTER_R15 || reg==ZYDIS_REGISTER_RSP ||
                !intel_decoder().read(image.at(it->ip,true),ins,args) || ins.operand_count_visible!=2 ||
                args[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                (ins.mnemonic!=ZYDIS_MNEMONIC_MOV && ins.mnemonic!=ZYDIS_MNEMONIC_LEA)) break;
            if (root(args[0].reg.value)!=reg) continue;
            if (args[0].reg.value!=reg) break;
            writer.text+=" ; +0x"+hex_rva(it->ip)+" "+format_flow_instruction(image,it->ip,it->length,{});
            reg=base(args[1]);
            ++steps;
        }
        return;
    }
    // A tested register can be a field load or a saved copy of RAX.
    // Describe the register, without claiming that a call defined it.
    if (args[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return;
    auto reg=args[0].reg.value;
    if (args[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE &&
        (args[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || args[1].reg.value!=reg)) return;
    const Op *copy=nullptr;
    for (auto it=block.rbegin()+1;it!=block.rend();++it) {
        if (it->flow==Flow::Call) {
            if (it->target==missing || it->target==it->ip+it->length || root(reg)!=ZYDIS_REGISTER_RAX) return;
            if (copy) writer.text+=" ; +0x"+hex_rva(copy->ip)+" "+format_flow_instruction(image,copy->ip,copy->length,{});
            writer.text+=" ; "+std::string(ZydisRegisterGetString(reg))+" after +0x"+hex_rva(it->ip)+" call +0x"+hex_rva(it->target);
            return;
        }
        if (!intel_decoder().read(image.at(it->ip,true),ins,args) || ins.operand_count_visible!=2 ||
            args[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            (ins.mnemonic!=ZYDIS_MNEMONIC_MOV && ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX &&
             ins.mnemonic!=ZYDIS_MNEMONIC_MOVSX && ins.mnemonic!=ZYDIS_MNEMONIC_MOVSXD && ins.mnemonic!=ZYDIS_MNEMONIC_XOR)) return;
        if (root(args[0].reg.value)!=root(reg)) continue;
        if (copy || args[0].reg.value!=reg || ins.mnemonic==ZYDIS_MNEMONIC_XOR) return;
        if (args[1].type==ZYDIS_OPERAND_TYPE_MEMORY) {
            if (it->ip==described) return;
            writer.text+=" ; +0x"+hex_rva(it->ip)+" "+format_flow_instruction(image,it->ip,it->length,{});
            return;
        }
        if (args[1].type!=ZYDIS_OPERAND_TYPE_REGISTER) return;
        copy=&*it;
        reg=args[1].reg.value;
    }
}

struct BranchDecision {
    std::optional<bool> taken;
    std::uint32_t via=missing;
    bool predicate=false;
    bool via_taken=false;
    bool complete_flags=false;
    std::string evidence;
    std::string basis() const {
        return via==missing ? evidence : " via +0x"+hex_rva(via)+(via_taken ? " taken" : " fall-through");
    }
};

// A direct Jcc or JMP preserves both the GPRs and vector lanes. Only
// bridge an edge when every path to this block has to pass through it.
// Keep the edge in the bounded prefix as a barrier for stack history.
static void extend_branch_inputs(const FlowAnalysis &g,unsigned block,std::uint32_t entry,
                                 std::uint32_t writer,branch::Values &inputs,
                                 std::array<Op,branch::Values::limit+1> &joined) {
    auto &code=inputs.code;
    if (code.empty() || code.size()+2>joined.size() || code.front().ip==entry || g.cfg->external(block) ||
        g.cfg->call_entry(block,entry) || writer<code.front().ip || writer>code.back().ip) return;
    const auto pred=g.cfg->predecessors(block);
    if (pred.size()!=1 || pred[0]==block) return;
    const auto &parent=g.cfg->blocks[pred[0]];
    const auto &tail=g.code.ops[parent.last];
    if (parent.first==parent.last || (tail.flow!=Flow::Jump && tail.flow!=Flow::Conditional)) return;
    ZydisDecodedInstruction ins;
    if (!intel_decoder().read(inputs.image.at(tail.ip,true),ins,nullptr)) return;
    if (xref::conditions::flag_branch(ins)) {
        if (parent.taken!=parent.fall && (parent.taken==block || parent.fall==block)) {
            inputs.via_taken=parent.taken==block;
            inputs.via_cc=(ins.opcode&15)^!inputs.via_taken;
        }
    } else if (ins.mnemonic!=ZYDIS_MNEMONIC_JMP || !ins.raw.imm[0].is_relative) return;
    const auto length=std::min<std::size_t>({joined.size()-code.size(),9,parent.last-parent.first+1});
    std::copy_n(g.code.ops.begin()+parent.last+1-length,length,joined.begin());
    std::copy(code.begin(),code.end(),joined.begin()+length);
    code=std::span(joined).first(length+code.size());
    inputs.edge=&joined[length-1];
}

// Render a path only when its guard directions participated in the
// proof. A single fixed edge keeps the ordinary guard coordinates.
static void describe_decision(BranchDecision &out,const PathDecision &path) {
    if (!path.direction || !path.count) return;
    out.taken=path.direction;
    if (path.count==1) {
        out.via=path.first;
        out.via_taken=path.first_taken;
        return;
    }
    out.via=missing;
    const auto edge=[](std::uint32_t ip,bool taken) {
        return "+0x"+hex_rva(ip)+(taken ? " taken" : " fall-through");
    };
    out.evidence=" via "+edge(path.first,path.first_taken);
    if (path.count>2) out.evidence+=" and "+std::to_string(path.count-2)+" intervening guards";
    out.evidence+=", "+edge(path.last,path.last_taken);
}

NativeAnswer branch_writers(const FlowAnalysis &g,const Image &image,unsigned block,unsigned use,
                            std::uint32_t entry,unsigned limit,BranchDecision *choice=nullptr,const Choice *compact=nullptr,
                            bool terse=false) {
    using namespace xref::conditions;
    const auto ip=g.code.ops[use].ip;
    // Guards already know the branch and destination. Collect just the
    // producers, skipping the independent assembly/flag preview for branch.
    NativeAnswer out;
    ZydisDecodedInstruction ins;
    if (!choice) {
        out=branch_instruction(image,ip,terse,&ins);
        if (!out.error.empty()) return out;
    } else if (!intel_decoder().read(image.at(ip,true),ins,nullptr)) return out;
    BranchFlags flags(ins);
    if (!flags.required) return out;
    // Read only the requested subset of flags. A partial definition
    // (e.g. INC preserving CF) leaves a new, strictly smaller request
    // at its producer. Edges apply to the flags still live at that point.
    const bool prove=flag_branch(ins) && g.code.partial.empty() && !g.code.overlapping &&
        !g.code.resume && !g.code.switch_limited;
    BranchDecision decision;
    std::string literal_hint;
    unsigned hinted=0;
    FloatOperands scalars{};
    std::uint32_t described=missing,possible=0;
    const auto &cfg=*g.cfg;
    const auto &ir=cfg.micro_ir();
    auto left=std::min(65536u,origin_join_work(cfg)*2);
    bool bounded=false;
    struct Need {unsigned before; ZyanU32 pending; std::uint32_t states;};
    std::vector<Need> requests{{use,flags.required,UINT32_MAX}};
    for (std::size_t n=0;n<requests.size();++n) {
        if (!left) {bounded=true;break;}
        const auto [before,pending,states]=requests[n];
        const SSARegister reg{SSARegister::Bank::Flag,0,pending};
        const BraunSSA values(cfg,entry,before,left,image,reg,
                              [&](unsigned pos,const MicroOp &op) {
            // Calls are barriers. A decoded APX instruction without a
            // requested flag effect belongs in this same SSA read, even
            // on a back edge. Never start a second identical request.
            const auto &item=cfg.instructions[pos];
            if (op || item.flow==Flow::Call) return BraunSSA::Step::Barrier;
            const auto summary=decode_apx_data(image.at(item.ip,true),image.pe.image_base+item.ip);
            if (!summary.length || summary.length!=item.length) return BraunSSA::Step::Barrier;
            return summary.flags_written&pending ? BraunSSA::Step::Write : BraunSSA::Step::Pass;
        });
        auto constrain=[&](unsigned src,unsigned dst,std::uint32_t set) {
            // Cite at most one edge in this proof. Other edges keep the
            // superset, so an uncited guard cannot decide the branch.
            const auto &b=cfg.blocks[src];
            const auto &tail=cfg.instructions[b.last];
            if (!prove || tail.flow!=Flow::Conditional || b.taken==b.fall || tail.ip==ip ||
                (dst!=b.taken && dst!=b.fall) ||
                (decision.via!=missing && (decision.via!=tail.ip || decision.via_taken!=(dst==b.taken)))) return set;
            const auto guard=ir.read(image,tail.ip,tail.length);
            if (!guard || !flag_branch(*guard.ins)) return set;
            const auto edge=condition_set(guard.ins->opcode^unsigned(dst==b.fall));
            const auto narrowed=set&forget(edge,~pending);
            if (narrowed!=set) {
                decision.via=tail.ip;
                decision.via_taken=dst==b.taken;
            }
            return narrowed;
        };
        auto collect=[&](const BraunSSA::Value &v,std::uint32_t set) {
            if (v.kind!=BraunSSA::Kind::Write) {
                flags.unresolved|=pending;
                possible|=set;
                return;
            }
            const auto address=cfg.instructions[v.position].ip;
            const auto live=flags.scan(image,address,pending,prove ? &set : nullptr,&ir);
            if (live) requests.push_back({v.position,live,set});
            else possible|=set;
        };
        if (!values.project(states,left,constrain,collect)) bounded=true;
    }
    if (prove && possible && !bounded) {
        const auto predicate=condition_set(ins.opcode),taken=possible&predicate;
        if (!taken || taken==possible) decision.taken=taken!=0;
        else if (flags.writers.size()==1 && decision.via==missing) {
            const auto &writer=flags.writers.front();
            const auto first=g.cfg->blocks[block].first;
            std::span<const Op> code=std::span(g.code.ops).subspan(first,use-first);
            std::array<Op,branch::Values::limit+1> joined;
            branch::Values values{image,code,g.origin,g.cfg.get()};
            extend_branch_inputs(g,block,entry,writer.line.rva,values,joined);
            if (branch::integer_writer(writer.mnemonic))
                decision.taken=values.fixed(writer.line.rva,predicate,writer.mask&~flags.unresolved,decision.evidence);
            else if (scalar_compare_width(writer.mnemonic) && !flags.unresolved && writer.mask==flags.required)
                decision.taken=values.floating(writer.line.rva,predicate,scalars,decision.evidence);
            described=values.described;
            hinted=values.hint;
        }
        // Carrying the same flags across two Jcc instructions can
        // require both edges. A single-edge description would omit
        // part of the proof even when there is no intervening writer.
        if (!decision.taken && flags.writers.size()==1 && !flags.unresolved &&
            flags.writers.front().mask==flags.required &&
            branch::integer_writer(flags.writers.front().mnemonic)) {
            // An operand literal belongs to its physical comparison.
            // A new path proof must not move it away from that row.
            literal_hint=std::move(decision.evidence);
            decision.evidence.clear();
            describe_decision(decision,known_path(image,g.code,cfg,entry,use,left));
            if (!decision.taken) {
                decision.taken=branch::from_registers(image,g.code,cfg,entry,flags.writers.front().line.rva,
                                                      predicate,flags.required,hinted,decision.evidence);
                if (decision.taken) decision.via=missing;
            }
        }
        if (decision.taken) {
            if (choice) *choice=decision;
            else out.lines.front().text+=(*decision.taken ? " ; always taken" : " ; never taken")+decision.basis();
        }
    }
    if (flags.writers.size()>1)
        std::sort(flags.writers.begin(),flags.writers.end(),[](const auto &a,const auto &b){return a.line.rva<b.line.rva;});
    for (const auto &writer:flags.writers) {
        if (out.lines.size()==limit) { out.limited=true; break; }
        const bool single=flags.writers.size()==1 && !flags.unresolved && !bounded;
        const bool simplify=single && compact && choice && !choice->taken.has_value() &&
            writer.mask==flags.required && flag_branch(ins) && !g.code.overlapping && !image.project;
        const auto first=g.cfg->blocks[block].first;
        if (simplify && scalar_compare_width(writer.mnemonic) && use>first) {
            const auto &prev=g.code.ops[use-1], &jump=g.code.ops[use];
            if (writer.line.rva==prev.ip && prev.ip+prev.length==jump.ip && jump.target!=missing) {
                auto condition=float_branch_condition(image,prev.ip,ins.mnemonic,scalars,compact->taken);
                if (!condition.empty()) {
                    std::erase(condition,' ');
                    selected_guard(out.lines.emplace_back(writer.line),std::move(condition),jump,compact->taken);
                    choice->predicate=true;
                    continue;
                }
            }
        }
        out.lines.push_back(flags.describe(image,writer,scalars));
        if (single && (writer.mnemonic==ZYDIS_MNEMONIC_CMP || writer.mnemonic==ZYDIS_MNEMONIC_TEST)) {
            comparison_sources(image,std::span(g.code.ops).subspan(first,use-first),out.lines.back(),
                               g.code.ops[use],ins.mnemonic,simplify ? compact : nullptr,
                               (choice ? *choice : decision).predicate,described);
        }
        if (!literal_hint.empty()) out.lines.back().text+=" ;"+literal_hint;
        else if (!decision.taken && !decision.evidence.empty()) out.lines.back().text+=" ;"+decision.evidence;
    }
    if (choice) choice->complete_flags=!flags.unresolved && !bounded && !out.limited && !flags.writers.empty();
    if (terse) out.scope=flags.writers.size()==1 ? "flags" : "flags on known paths";
    else out.scope=flags.writers.size()==1 ? "flag producer on a known predecessor path" : "flag sources on known predecessor paths";
    if (flags.unresolved || bounded) out.scope+=bounded ? "; partial: flag search budget" : "; additional flag sources unresolved";
    return out;
}

// Use the same prefix for an explicit register and for the value stored
// into a stack slot. Independent entries stop both walks. Allocate at
// most once, and only for a long path.
unsigned first_xmm_repeat(const Image &,std::span<const Op>,unsigned first,unsigned last);
struct OriginHistory {
    struct Repeat { std::uint32_t last,first; unsigned count; };
    std::array<std::uint32_t,128> local;
    std::unique_ptr<std::uint32_t[]> extended;
    std::span<std::uint32_t> history;
    std::vector<Repeat> repeats;
    std::size_t begin;
    unsigned block,pos;
    bool reached=false,join=false,exhausted=false,external_root=false;

    struct Exit { unsigned block; };
    OriginHistory(const FlowAnalysis &g,const Image &image,std::uint32_t entry,Exit exit,unsigned budget)
        : OriginHistory(g,image,entry,g.cfg->blocks[exit.block].last,budget,true,false,false,true) {}

    OriginHistory(const FlowAnalysis &g,const Image &image,std::uint32_t entry,unsigned before,
                  unsigned budget,bool walk,bool vector=false,bool block_only=false,bool inclusive=false)
        : history(std::span(local).first(std::min<std::size_t>(local.size(),budget))),
          begin(history.size()),block(g.cfg->owner[before]),pos(before+unsigned(inclusive)) {
        const auto &ops=g.code.ops;
        const auto &cfg=*g.cfg;
        const auto grow=[&] {
            if (begin) return true;
            if (history.size()>=budget) return false;
            extended=std::make_unique_for_overwrite<std::uint32_t[]>(budget);
            begin=budget-history.size();
            std::copy(history.begin(),history.end(),extended.get()+begin);
            history={extended.get(),budget};
            return true;
        };
        // A sole-predecessor cycle with no entry cannot supply another
        // distinct definition once every block has been inspected.
        for (std::size_t steps=0;steps<cfg.blocks.size();++steps) {
            const auto first=cfg.blocks[block].first;
            while (pos>first) {
                if (!grow()) {exhausted=true;return;}
                history[--begin]=ops[--pos].ip;
                if (vector) {
                    const auto start=first_xmm_repeat(image,ops,first,pos);
                    if (start!=pos) {
                        repeats.push_back({ops[pos].ip,ops[start].ip,pos-start+1});
                        pos=start;
                    }
                }
            }
            if (block_only) return;
            const auto pred=cfg.predecessors(block);
            if (cfg.external(block) || cfg.call_entry(block,entry)) {
                join=!pred.empty();
                external_root=pred.empty() && !cfg.call_entry(block,entry);
                return;
            }
            if (ops[first].ip==entry) {
                reached=pred.empty();
                join=!reached;
                return;
            }
            join=pred.size()>1;
            if (!walk || pred.size()!=1) return;
            block=pred.front();
            pos=cfg.blocks[block].last+1;
        }
        exhausted=true;
    }
    std::span<const std::uint32_t> path() const {return history.subspan(begin);}
};

// The shared SSA cut rejects a lap with a bypass, extra entry or
// second update. Only replay the incoming expression for presentation.
std::optional<NativeAnswer> induction_source(const FlowAnalysis &g,const Image &image,unsigned header,
        std::uint32_t entry,std::string_view reg,bool known_entry,bool show_candidates) {
    auto budget=origin_join_work(*g.cfg);
    auto effect=induction_effect(image,*g.cfg,entry,header,reg,budget);
    if (!effect) return {};
    const auto use=g.code.ops[g.cfg->blocks[effect->header].first].ip;
    std::optional<OriginHistory> initial;
    std::span<const std::uint32_t> path;
    if (effect->initial!=missing) {
        initial.emplace(g,image,entry,OriginHistory::Exit{effect->initial},budget);
        if (!initial->reached) return {};
        path=initial->path();
    }
    auto source=g.scan();
    source.expand_returns=true;
    source.show_candidates=show_candidates;
    auto out=origin_query(image,entry,use,reg,UINT32_MAX,path,known_entry,&source);
    source.qualify(out);
    const bool initial_unknown=source.uncertain || !source.pending.empty();
    if (!effect->update && out.lines.empty()) return {};
    out.scope=std::string(effect->update ? "loop-carried " : "loop invariant ")+std::string(reg)+" at +0x"+hex_rva(use);
    if (initial_unknown) out.scope+="; initial source unresolved";
    source.assumptions.note(out,image);
    if (effect->update) {
        if (source.candidate_from<out.lines.size()) out.lines[source.candidate_from].text.insert(0,"initial: ");
        else if (source.candidate_from==UINT32_MAX && !out.lines.empty()) out.lines.front().text.insert(0,"initial: ");
        effect->update->text.insert(0,"each iteration: ");
        out.lines.push_back(std::move(*effect->update));
    }
    return out;
}

// Replay short predecessor paths. Keep each operand paired with the writes
// on its own incoming edge. For an incomplete graph, use only direct
// predecessors, without assuming their entry state or crossing a jump table.
enum class JoinKind { Operands, Stack, Direct };
std::optional<NativeAnswer> joined_paths(const FlowAnalysis &g,const Image &image,unsigned join,std::uint32_t entry,
                                        std::uint32_t use,std::string_view reg,std::span<const std::uint32_t> tail,
                                        bool known_entry,unsigned limit,JoinKind kind,bool follow_xmm=false) {
    const bool direct=kind==JoinKind::Direct;
    const auto pred=g.cfg->predecessors(join);
    const auto entry_block=g.cfg->block_at(entry);
    if (entry_block==missing || join==entry_block || g.cfg->external(join) || g.cfg->call_entry(join,entry) ||
        pred.size()<2 || pred.size()>4) return {};
    std::vector<std::vector<NativeLine>> paths;
    bool unresolved=false;
    OriginAssumptions assumptions;
    std::string vector_part;
    std::vector<std::uint32_t> code;
    for (auto id : pred) {
        bool invocation=known_entry && !direct;
        if (direct) {
            const auto &edge=g.cfg->blocks[id];
            if ((edge.taken!=join && edge.fall!=join) || edge.last-edge.first+1+tail.size()>128) return {};
            code.clear();
            for (auto i=edge.first;i<=edge.last;++i) code.push_back(g.code.ops[i].ip);
        } else {
            if (tail.size()>=128) return {};
            OriginHistory path(g,image,entry,OriginHistory::Exit{id},128-static_cast<unsigned>(tail.size()));
            // Separate cleanup entries can supply local stores, but
            // never the argument registers of the original invocation.
            if (!path.reached && !path.external_root) return {};
            invocation&=path.reached;
            code.assign(path.path().begin(),path.path().end());
        }
        code.insert(code.end(),tail.begin(),tail.end());
        auto scan=g.scan();
        // Compare the original roles on every path. Combining two operands
        // beforehand can hide the only row identifying a predecessor.
        scan.context.separate_inputs=true;
        scan.follow_xmm=follow_xmm;
        auto source=origin_query(image,entry,use,reg,UINT32_MAX,code,invocation,&scan);
        if (!source.error.empty() || (direct && source.lines.empty())) return {};
        unresolved|=scan.uncertain || !scan.pending.empty() || !scan.xmm_pending.empty();
        if (direct) unresolved|=scan.stack_read.has_value() || scan.needs_stack_path || scan.needs_operand_paths;
        if (reg.starts_with("xmm")) vector_part=source.scope.substr(0,source.scope.find(';'));
        assumptions.merge(scan.assumptions);
        paths.push_back(std::move(source.lines));
    }
    const auto &first=paths.front();
    auto common=[&](std::size_t pos,bool reverse) {
        const auto &row=first[reverse ? first.size()-1-pos : pos];
        return std::all_of(paths.begin()+1,paths.end(),[&](const auto &rows){
            if (pos>=rows.size()) return false;
            const auto &other=rows[reverse ? rows.size()-1-pos : pos];
            return OriginScan::same_line(row,other);
        });
    };
    std::size_t prefix=0,suffix=0;
    while (prefix<first.size() && common(prefix,false)) ++prefix;
    auto shortest=first.size();
    for (const auto &rows : paths) shortest=std::min(shortest,rows.size());
    while (suffix<shortest-prefix && common(suffix,true)) ++suffix;
    NativeAnswer out;
    if (!vector_part.empty()) out.scope=vector_part+"; ";
    else if (!direct) out.scope=kind==JoinKind::Stack ? "stack " : "operand ";
    out.scope+=direct ? "known incoming edges" : "definitions at control-flow join";
    if (unresolved) out.scope+="; additional sources unresolved";
    assumptions.note(out,image);
    auto append=[&](NativeLine row) {
        if (out.lines.size()<limit) out.lines.push_back(std::move(row));
        else out.limited=true;
    };
    for (std::size_t n=0;n<prefix;++n) append(first[n]);
    for (std::size_t i=0;i<paths.size();++i) {
        const auto via="via +0x"+hex_rva(g.code.ops[g.cfg->blocks[pred[i]].first].ip)+": ";
        for (auto n=prefix;n<paths[i].size()-suffix;++n) {
            paths[i][n].text.insert(0,via);
            append(std::move(paths[i][n]));
        }
    }
    for (auto n=first.size()-suffix;n<first.size();++n) append(first[n]);
    return out;
}

// Trace each still-live vector lane over its incoming edges. Revisiting the
// same block and lanes adds no evidence, including around loop back edges.
void xmm_predecessors(const FlowAnalysis &g,const Image &image,unsigned header,std::uint32_t entry,
                      std::span<const XmmPart> live,bool known_entry,NativeAnswer &out,const OriginScan &query) {
    const auto use=g.code.ops[g.cfg->blocks[header].first].ip;
    unsigned remaining=std::min(65536u,origin_join_work(*g.cfg)*2);
    bool bounded=false,unresolved=false;
    OriginAssumptions assumptions;
    struct Evidence {std::uint32_t use; unsigned sequence; NativeLine line;};
    std::vector<Evidence> found;
    std::vector<OriginScan::Attachment> attachments;
    auto scan=[&](XmmPart part,std::span<const std::uint32_t> path,bool at_entry) {
        auto source=g.scan();
        source.xmm_lanes=part.lanes;
        source.xmm_guarded=part.guarded;
        source.joined=query.joined;
        source.xmm_bits=query.xmm_bits;
        attachments.clear();
        source.attachments=&attachments;
        const auto reg=static_cast<ZydisRegister>(ZYDIS_REGISTER_XMM0+part.id);
        auto rows=origin_query(image,entry,use,ZydisRegisterGetString(reg),UINT32_MAX,path,
                              at_entry && known_entry,&source);
        unresolved|=source.uncertain || !rows.error.empty();
        assumptions.merge(source.assumptions);
        auto next=attachments.begin();
        unsigned order=0;
        for (unsigned i=0;i<rows.lines.size();++i) {
            auto &row=rows.lines[i];
            if (next!=attachments.end() && i>=next->first) {
                found.push_back({next->use,++order,std::move(row)});
                if (i+1==next->first+next->count) ++next;
            } else {
                order=0;
                found.push_back({row.rva,0,std::move(row)});
            }
        }
        return source.xmm_pending;
    };
    // Only enqueue a new operand when a physical instruction consumes
    // another register or lane. BraunSSA owns predecessor search and
    // phi elimination, including cycles through unchanged registers.
    struct Operand { unsigned before; XmmPart part; };
    std::vector<Operand> operands;
    std::unordered_map<std::uint64_t,unsigned> requested;
    const auto enqueue=[&](unsigned before,XmmPart part) {
        auto &seen=requested[std::uint64_t(before)*32+part.id];
        const auto lanes=part.lanes&~seen;
        if (!lanes) return;
        seen|=lanes;
        operands.push_back({before,{part.id,lanes,part.guarded&lanes}});
    };
    const auto &cfg=*g.cfg;
    for (auto part:live) enqueue(cfg.blocks[header].first,part);
    std::vector<std::uint32_t> path;
    for (std::size_t i=0;i<operands.size();++i) {
        const auto [before,part]=operands[i];
        if (!remaining) {bounded=true;break;}
        --remaining;
        const SSARegister reg{SSARegister::Bank::LowVector,part.id,part.lanes};
        // A call or an extended instruction needs the full prefix for
        // saved lanes, mask inputs and frame-relative spills. Resolve it
        // in the same transfer function as a linear vector query.
        BraunSSA ssa(cfg,entry,before,remaining,image,reg,
                     [](unsigned,const MicroOp &){return BraunSSA::Step::Write;});
        const auto inputs=ssa.sources();
        bounded|=ssa.bounded();
        unresolved|=inputs.unresolved;
        if (inputs.from_entry) {
            if (known_entry) scan(part,{},true);
            else unresolved=true;
        }
        for (auto pos:inputs.writers) {
            const auto first=cfg.blocks[cfg.owner[pos]].first;
            const auto length=pos-first+1;
            const auto size=std::min(length,remaining);
            if (!size) {bounded=true;break;}
            remaining-=size;
            path.clear();
            path.reserve(size);
            for (auto j=pos+1-size;j<=pos;++j) path.push_back(cfg.instructions[j].ip);
            const auto next=scan(part,path,false);
            if (size<length && !next.empty()) {bounded=true;continue;}
            for (auto input:next) enqueue(first,input);
        }
    }
    std::sort(found.begin(),found.end(),[](const Evidence &a,const Evidence &b) {
        if (a.use!=b.use) return a.use<b.use;
        if (a.sequence!=b.sequence) return a.sequence<b.sequence;
        if (a.line.rva!=b.line.rva) return a.line.rva<b.line.rva;
        if (a.line.text!=b.line.text) return a.line.text<b.line.text;
        return a.line.needs_array_bounds>b.line.needs_array_bounds;
    });
    found.erase(std::unique(found.begin(),found.end(),[](const Evidence &a,const Evidence &b) {
        return a.use==b.use && a.line.rva==b.line.rva && a.line.text==b.line.text;
    }),found.end());
    // A back edge can reach the writer already shown on the current path.
    const auto prefix=out.lines.size();
    for (auto &item:found) {
        auto &row=item.line;
        auto shown=std::span(out.lines).first(prefix);
        // A producer can serve multiple different loads. Keep it next to
        // each one unless the read itself is part of the displayed prefix.
        if (item.sequence && std::ranges::none_of(shown,[&](const auto &v){return v.rva==item.use;})) {
            out.lines.push_back(std::move(row));
            continue;
        }
        if (!OriginScan::reuse(shown,row)) out.lines.push_back(std::move(row));
    }
    const auto marker=out.scope.find("; earlier vector sources unresolved");
    if (marker!=out.scope.npos) out.scope.erase(marker,std::string_view("; earlier vector sources unresolved").size());
    constexpr std::string_view joined="; reaching definitions at control-flow join";
    if (out.scope.find(joined)==out.scope.npos) out.scope+=joined;
    if (bounded) out.scope+="; partial: predecessor search budget";
    if (unresolved) out.scope+="; additional sources unresolved";
    assumptions.note(out,image);
}

struct DeferredLoad {
    OriginScan::StackRead read;
    OriginAssumptions assumptions;
    std::string reference;
    std::vector<NativeLine> links;
};

// A saved argument can dominate many branches. Follow each candidate at
// its own read, never at the later join. Show a chain only when each link
// has a unique reaching definition all the way to a known function input.
std::vector<NativeLine> joined_inputs(const FlowAnalysis &g,const Image &image,std::uint32_t entry,std::string_view reg,
                                     OriginDefinitions &defs,unsigned &remaining,std::vector<DeferredLoad> &loads,unsigned offset) {
    struct Link {
        NativeLine row;
        std::string_view reg;
        bool base;
        std::string reference() const {return (base ? " ; base from +0x" : " ; from +0x")+hex_rva(row.rva);}
    };
    std::vector<NativeLine> extra;
    // Several alternatives can use the same saved register. Point each
    // consumer at the actual instruction and show that input only once.
    auto add=[&](Link &link,std::string note) {
        auto &row=link.row;
        if (link.reg==reg) for (auto &known:defs.lines) {
            if (known.rva!=row.rva) continue;
            if (known.text==row.text || known.text==row.text+note) {
                if (known.text==row.text) known.text+=note;
                known.needs_array_bounds|=row.needs_array_bounds;
                return;
            }
        }
        row.text+=note;
        if (!OriginScan::reuse(extra,row)) extra.push_back(std::move(row));
    };
    for (auto &writer:defs.lines) {
        if (!remaining) break;
        std::array<Link,2> links;
        unsigned count=0;
        auto wanted=reg;
        OriginAssumptions assumptions;
        while (remaining) {
            auto &row=count ? links[count-1].row : writer;
            const auto op=g.cfg->micro_ir().read(image,row.rva);
            if (!op) break;
            const auto m=op.ins->mnemonic;
            if (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVSX && m!=ZYDIS_MNEMONIC_MOVSXD &&
                m!=ZYDIS_MNEMONIC_MOVZX && m!=ZYDIS_MNEMONIC_LEA) break;
            // Use the same subregister and address rules as a linear trace.
            const std::array path{row.rva};
            auto scan=g.scan();
            scan.expand_operands=false;
            auto one=origin_query(image,entry,row.rva,wanted,1,path,false,&scan);
            --remaining;
            if (one.lines.size()!=1 || one.lines.front().text!=row.text) break;
            if (scan.stack_read && loads.size()<4) {
                // A stack reload may itself supply the base of the selected
                // load. Only publish its links after proving the stack source.
                auto &load=loads.emplace_back();
                load.read=*scan.stack_read;
                load.read.row=offset+static_cast<unsigned>(&writer-defs.lines.data());
                load.assumptions=assumptions;
                if (count) load.reference=links[0].reference();
                for (unsigned i=0;i<count;++i) {
                    auto &link=load.links.emplace_back(links[i].row);
                    link.text.insert(0,"input: ");
                    if (i+1<count) link.text+=links[i+1].reference();
                }
            }
            if (scan.pending.empty() || scan.uncertain || scan.needs_operand_paths) break;
            wanted=scan.pending;
            const auto &ops=g.code.ops;
            const auto pos=std::lower_bound(ops.begin(),ops.end(),row.rva,
                [](const Op &op,std::uint32_t at) {return op.ip<at;});
            if (pos==ops.end() || pos->ip!=row.rva) break;
            const auto index=static_cast<unsigned>(pos-ops.begin());
            auto prior=origin_definitions(*g.cfg,g.origin,image,index,entry,wanted,true,remaining);
            if (prior.unknown || prior.bounded || prior.lines.size()!=1) break;
            assumptions.merge(prior.assumptions);
            auto &source=prior.lines.front();
            if (prior.incoming) {
                const auto note=(scan.pending_base ? " ; base: " : " ; ")+source.text;
                defs.assumptions.merge(assumptions);
                writer.text+=count ? links[0].reference() : note;
                (count ? links[count-1].row : writer).needs_array_bounds|=source.needs_array_bounds;
                for (unsigned i=0;i<count;++i) add(links[i],i+1<count ? links[i+1].reference() : note);
                break;
            }
            if (count==links.size() || extra.size()+count==8 || source.rva==writer.rva) break;
            links[count++]={std::move(source),wanted,scan.pending_base};
        }
    }
    return extra;
}

NativeAnswer join_origin(const FlowAnalysis &g,const Image &image,unsigned header,std::uint32_t entry,
                         unsigned query,bool known_entry,const OriginScan &request,
                         std::vector<DeferredLoad> &loads,unsigned offset) {
    const auto reg=request.pending;
    NativeAnswer out;
    std::vector<NativeLine> inputs;
    if (auto loop=induction_source(g,image,header,entry,reg,known_entry,request.show_candidates)) out=std::move(*loop);
    else {
        unsigned remaining=origin_join_work(*g.cfg);
        SSARegister subject{};
        const auto head=g.cfg->blocks[header].first;
        auto defs=origin_definitions(*g.cfg,g.origin,image,head,entry,reg,known_entry,remaining,request.show_candidates,&subject);
        // Save writer identity before adding operand text. A function
        // input and a writer can share the first instruction's address.
        std::set<std::pair<std::uint32_t,std::string>> seen;
        if (!defs.barriers.empty())
            for (const auto &row:defs.lines) seen.emplace(row.rva,row.text);
        if (known_entry && !defs.bounded && remaining) inputs=joined_inputs(g,image,entry,reg,defs,remaining,loads,offset);
        // Leave all ordinary writers and barriers in place. Spend only
        // the unused budget on one-level SSA requests before the calls.
        // The same writer can also reach this use without an assumption.
        if (!defs.bounded && !defs.barriers.empty()) {
            for (auto pos:defs.barriers) {
                auto prior=origin_definitions(*g.cfg,g.origin,image,pos,entry,reg,known_entry,remaining);
                if (prior.bounded || !remaining) {defs.bounded=true;break;}
                for (auto &line:prior.lines) {
                    if (!seen.emplace(line.rva,line.text).second) continue;
                    line.text+=OriginScan::condition;
                    defs.lines.push_back(std::move(line));
                    defs.assumptions.merge(prior.assumptions);
                }
            }
        }
        for (auto &row:inputs) row.text.insert(0,"input: ");
        // A nearby switch does not make every temporary a live input.
        // Always show the SSA writers. Expand their operands only for
        // bytes consumed before the next fork, or the integer return.
        // The unique prefix already took us from this join to the
        // queried instruction without a local definition. A fork or
        // unrelated read before the query says nothing about its use.
        const auto used=[&] {
            using Route=FunctionCFG::Route;
            return g.cfg->project_from(query,remaining,[&](unsigned,const FlowInstruction &line) {
                const auto op=g.cfg->micro_ir().read(image,line.ip,line.length);
                if (!op) return Route::Reject;
                if (op.ins->mnemonic==ZYDIS_MNEMONIC_RET)
                    return subject.id==0 && subject.bits ? Route::Done : Route::Reject;
                if (line.flow==Flow::Call || micro::opaque(*op.ins)) return Route::Reject;
                const auto access=subject.access(op);
                if (access.read) return Route::Done;
                subject.bits&=~access.replaced;
                return subject.bits && line.flow==Flow::Next ? Route::Fall : Route::Reject;
            })==Route::Done;
        };
        const auto edges=g.cfg->predecessors(header);
        if (!offset && !request.pending_base && known_entry && inputs.empty() && defs.barriers.empty() &&
            !defs.bounded && !defs.incoming && defs.lines.size()==edges.size() &&
            edges.size()>=2 && edges.size()<=4 && !g.code.overlapping && !g.code.resume &&
            (!g.code.switches.empty() || g.cfg->instructions[query].flow==Flow::Stop) && used()) {
            for (const auto &writer:defs.lines) {
                if (!remaining || inputs.size()>=8) break;
                const auto pos=g.cfg->index_at(writer.rva);
                if (pos==missing || g.cfg->instructions[pos].flow==Flow::Call ||
                    g.cfg->blocks[g.cfg->owner[pos]].first==pos ||
                    std::ranges::find(edges,g.cfg->owner[pos])==edges.end()) continue;
                if (std::ranges::any_of(loads,[&](const auto &load) {
                    return load.read.row==static_cast<unsigned>(&writer-defs.lines.data());
                })) continue;
                OriginHistory local(g,image,entry,pos,std::min(remaining,128u),false,false,true,true);
                remaining-=static_cast<unsigned>(local.path().size());
                auto scan=g.scan();
                scan.context.separate_inputs=true;
                scan.joined=request.query_inputs;
                const auto room=static_cast<unsigned>(8-inputs.size());
                auto chain=origin_query(image,entry,writer.rva,reg,room+1,local.path(),false,&scan);
                if (!chain.error.empty() || chain.limited || chain.lines.size()<2 ||
                    chain.lines.front().rva!=writer.rva || chain.lines.front().text!=writer.text) continue;
                auto rows=std::span(chain.lines).subspan(1);
                if (std::ranges::none_of(rows,[&](const auto &row) {return row.rva!=writer.rva;})) continue;
                for (auto &row:rows) {
                    row.text.insert(0,"via +0x"+hex_rva(writer.rva)+": ");
                    inputs.push_back(std::move(row));
                }
                defs.assumptions.merge(scan.assumptions);
                defs.unknown|=scan.uncertain || !scan.pending.empty() || !scan.xmm_pending.empty() ||
                              scan.needs_operand_paths || scan.needs_stack_path || scan.stack_read.has_value();
            }
        }
        out.lines=std::move(defs.lines);
        out.scope="reaching definitions at control-flow join";
        if (defs.bounded) out.scope+="; partial: predecessor search budget";
        if (!defs.barriers.empty() || (!defs.bounded && (defs.unknown || out.lines.empty())))
            out.scope+="; additional sources unresolved";
        defs.assumptions.note(out,image);
    }
    if (request.pending_bounds) for (auto &row:out.lines) row.needs_array_bounds=true;
    if (request.pending_base) for (auto &row:out.lines) row.text.insert(0,"base: ");
    for (auto &row:inputs) out.lines.push_back(std::move(row));
    return out;
}

// A failed optional slice must not spend the budget reserved for
// another operand's input chain or the next ordinary frame proof.
struct StackWork {
    unsigned primary=768,nearby=768;
    bool truncated=false;
    // Reserve a separate, shared allowance for direct register inputs.
    // Resolving aliases of one nested load must not starve the following
    // stores of their own immediate evidence. Never renew per store.
    unsigned inputs=primary;
    static StackWork for_origin(const FlowAnalysis &g) {
        // Account for predecessor indexing, normalization, reverse walks
        // and a second visit after alias information is lost at a join.
        const auto units=static_cast<unsigned>(std::clamp<std::size_t>(12*g.code.ops.size(),768,65536));
        return {units,units};
    }
};

// A bounded proof may still be answered by an independent nearby
// store. Never use it to bypass an ambiguous write or an extra entry.
std::optional<StackOrigin> stack_predecessors(const FlowAnalysis &g,const Image &image,std::uint32_t entry,
                                             std::uint32_t ip,const OriginScan::StackRead &read,StackWork &work) {
    if (g.cfg->block_at(ip)==missing) return {};
    const bool closed=g.code.partial.empty() && !g.code.switch_limited && !g.code.overlapping && !g.code.resume;
    auto source=stack_origin(image,*g.cfg,entry,ip,read,work.primary,g.origin,closed ? &work.nearby : nullptr);
    work.truncated|=!source && !work.primary;
    return source;
}

// A query at the entry itself normally has no guarding edges. Give that
// query a bounded register-read summary only when all paths close locally.
static std::string closed_entry_reads(const FlowAnalysis &g,const Image &image,FlowRange range) {
    const auto &code=g.code;
    if (code.ops.empty() || code.ops.size()>256 || g.cfg->blocks.size()>64 || !g.cfg->entries.empty() ||
        !code.partial.empty() || code.overlapping || code.resume || code.switch_limited ||
        g.cfg->has_extra_entry(range.start) || code.ops.front().ip!=range.start) return {};
    if (range.end) {
        const auto piece=image.runtime_piece(range.start);
        if (!piece || piece->entry!=range.start || piece->begin!=range.start ||
            piece->entry_end!=*range.end || piece->end!=*range.end || piece->handler || piece->handler_flags) return {};
    } else if (image.preceding_export(range.start)!=range.start) return {};
    if (image.go_code(range.start) || (!image.sysv_abi() && image.vectorcall_entry(range.start)) ||
        (image.is_elf() && image.has_entry() && image.pe.entry_rva==range.start)) return {};

    EntryReads reads(image.sysv_abi());
    std::array<EntryReads::Live,64> inputs{};
    inputs[0]=reads.initial();
    std::uint64_t seen=1,pending=1;
    bool returned=false;
    unsigned left=512;
    while (pending) {
        const auto id=std::countr_zero(pending);
        pending&=pending-1;
        const auto &block=g.cfg->blocks[id];
        auto live=inputs[id];
        for (unsigned i=block.first;i<=block.last;++i)
            if (!left-- || !reads.inspect(image,code.ops[i],live)) return {};
        const auto flow=code.ops[block.last].flow;
        if (flow==Flow::Stop) { returned=true; continue; }
        auto enqueue=[&](unsigned target) {
            if (target==missing) return false;
            auto &in=inputs[target];
            const auto before=in;
            const auto bit=UINT64_C(1)<<target;
            if (seen&bit) in.merge(live);
            else in=live;
            if (!(seen&bit) || before!=in) pending|=bit;
            seen|=bit;
            return true;
        };
        if (flow==Flow::Conditional) {
            BranchDecision decision;
            branch_writers(g,image,id,block.last,range.start,1,&decision);
            if (decision.taken!=false && !enqueue(block.taken)) return {};
            if (decision.taken!=true && !enqueue(block.fall)) return {};
        } else if (!enqueue(flow==Flow::Jump ? block.taken : block.fall)) return {};
    }
    if (!returned) return {};
    auto result=reads.note();
    // Use the same frame coordinates and alias checks as an origin query.
    // A missing stack witness says nothing about other stack arguments.
    StackWork work{256,0};
    unsigned reported=0;
    for (unsigned i=0;i<reads.load_count() && work.primary && reported<(image.sysv_abi() ? 3u : 8u);++i) {
        const auto &load=reads.load(i);
        const auto ip=load.ip;
        const auto origin=stack_predecessors(g,image,range.start,ip,{0,load.bits,0},work);
        if (!origin || origin->incoming.empty() || origin->assumes_call_frame ||
            result.find(origin->incoming+"@")!=std::string::npos) continue;
        result+=origin->incoming+"@+0x"+hex_rva(ip);
        ++reported;
    }
    return result;
}

// A CALL or an open exit precludes a complete set. Positive witnesses
// before that transfer can still answer which input a particular load,
// test or arithmetic operation reads. Keep copies distinct from uses.
struct PrefixRead {
    enum Kind { Missing, Copy, Store, Operation, Address, Control };
    Kind kind=Missing;
    std::uint32_t ip=0;
    ZydisRegister reg=ZYDIS_REGISTER_NONE;
    ZydisMnemonic mnemonic=ZYDIS_MNEMONIC_INVALID;
    unsigned mask=0,live=0;
    std::uint32_t via=missing;

    void consider(const Op &op,const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v,
                  const EntryReads::Registers::Use &use,std::uint32_t transfer=missing) {
        if (kind && via==missing && transfer!=missing) return;
        const auto m=ins.mnemonic;
        Kind candidate=Operation;
        if (v[use.index].type==ZYDIS_OPERAND_TYPE_MEMORY)
            candidate=m==ZYDIS_MNEMONIC_LEA ? Operation : Address;
        else if (op.flow==Flow::Call || op.flow==Flow::IndirectJump) candidate=Control;
        else if (m==ZYDIS_MNEMONIC_PUSH || (use.index==1 && v[0].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                 (m==ZYDIS_MNEMONIC_MOV || xmm_store_copy(ins,v)))) candidate=Store;
        else if (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVD || m==ZYDIS_MNEMONIC_MOVQ ||
                 m==ZYDIS_MNEMONIC_VMOVD || m==ZYDIS_MNEMONIC_VMOVQ ||
                 m==ZYDIS_MNEMONIC_MOVSS || m==ZYDIS_MNEMONIC_MOVSD ||
                 m==ZYDIS_MNEMONIC_VMOVSS || m==ZYDIS_MNEMONIC_VMOVSD || xmm_full_copy(ins) ||
                 (use.id>=16 && !(use.mask&1) && xmm_scalar_result_bits(ins)))
            candidate=Copy;
        if (candidate>kind || (via!=missing && transfer==missing))
            *this={candidate,op.ip,use.reg,m,use.mask,use.live,transfer};
    }
    static void separate(std::string &out) {
        out+=out.empty() ? "; Win64 prefix reads (partial): " : ",";
    }
    void append(std::string &out) const {
        if (!kind) return;
        separate(out);
        const auto x=xmm_id(reg);
        if (x>=0 && live!=1 && live!=3 && live!=15) out+=xmm_part({unsigned(x),live});
        else {
            out+=ZydisRegisterGetString(reg);
            if (x>=0 && live!=15) out+=live==1 ? ".lo32" : ".lo64";
        }
        out+=':';
        if (via!=missing) out+="fwd@+0x"+hex_rva(via)+"->";
        if (x<0 && live!=mask) out+="part-";
        switch (kind) {
        case Copy: out+="copy"; break;
        case Store: out+="store"; break;
        case Address: out+="addr"; break;
        default: out+=ZydisMnemonicGetString(mnemonic); break;
        }
        out+="@+0x"+hex_rva(ip);
    }
};

static bool outside_transfer(const Op &op,const ZydisDecodedInstruction &ins,
                             const ZydisDecodedOperand *v,FlowRange range) {
    return (op.flow==Flow::Call || op.flow==Flow::Jump) && op.target!=missing &&
        (op.target<range.start || op.target>=*range.end) && ins.operand_count_visible==1 &&
        v[0].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && v[0].imm.is_relative &&
        std::int64_t(op.ip)+op.length+v[0].imm.value.s==op.target;
}

static bool explicit_use(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v,
                         const EntryReads::Registers::Use &use) {
    if (use.index>=ins.operand_count_visible || use.mask!=use.live || ins.meta.category==ZYDIS_CATEGORY_CMOV ||
        (v[use.index].actions&ZYDIS_OPERAND_ACTION_CONDREAD)) return false;
    if (use.id<16) return true;
    const auto bits=xmm_numeric_source_bits(ins);
    return bits && use.mask==(bits==32 ? 1u : 3u);
}

static void forwarded_reads(const Image &,const Op &,EntryReads::Live,
                            std::array<PrefixRead,20> &,unsigned &,bool explicit_only=false);

struct CopyUses {
    unsigned local=64,extra=64,child_left=32;
    std::uint32_t transfer=missing;
    std::array<PrefixRead,20> child{};
};

// A copy can be only a save. Prefer a consumer of the destination
// in the same block. At a direct transfer either the destination or
// the unchanged original can supply a read in the target.
// Never interpret the destination register as a new incoming input.
static void append_copy_use(std::string &out,const FlowAnalysis &g,const Image &image,std::uint32_t ip,
                            FlowRange range,CopyUses &work,const PrefixRead *source=nullptr) {
    auto &remaining=work.local;
    if (!remaining) return;
    const auto &ops=g.code.ops;
    auto at=std::ranges::lower_bound(ops,ip,{},&Op::ip);
    if (at==ops.end() || at->ip!=ip || at->flow!=Flow::Next) return;
    const auto last=ops.begin()+g.cfg->blocks[g.cfg->owner[at-ops.begin()]].last;
    if (at==last) return;
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
    --remaining;
    if (!intel_decoder().read_data(image.at(ip,true),ins,v) || ins.length!=at->length ||
        ins.operand_count_visible!=2 || v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        !(v[0].actions&ZYDIS_OPERAND_ACTION_WRITE) || ins.encoding==ZYDIS_INSTRUCTION_ENCODING_EVEX ||
        (source ? v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || source->reg!=v[1].reg.value :
                  v[1].type!=ZYDIS_OPERAND_TYPE_MEMORY)) return;
    const auto dest=v[0].reg.value;
    const auto r=gpr_number(dest),x=xmm_id(dest);
    unsigned id,mask;
    if (r>=0) {
        if (r==4 || ins.mnemonic!=ZYDIS_MNEMONIC_MOV || v[0].size!=v[1].size || v[0].size<32) return;
        id=r;
        mask=EntryReads::bytes(dest,v[0].size);
    } else {
        if (x<0 || x>=16 || dest>ZYDIS_REGISTER_XMM15) return;
        id=16+x;
        const auto m=ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_MOVSS || m==ZYDIS_MNEMONIC_VMOVSS) mask=1;
        else if (m==ZYDIS_MNEMONIC_MOVSD || m==ZYDIS_MNEMONIC_VMOVSD) mask=3;
        else if (source && xmm_full_copy(ins)) mask=15;
        else return;
    }
    if (source && source->live!=mask) return;
    EntryReads scan(false);
    scan.vectors=16;
    EntryReads::Live live{};
    unsigned original=id;
    if (source) original=x<0 ? gpr_number(source->reg) : 16+xmm_id(source->reg);
    if (original>=live.lanes.size()) return;
    live[id]=live[original]=static_cast<std::uint8_t>(mask);
    auto append=[&](const PrefixRead &read) {
        if (read.via!=missing) out+="->fwd@+0x"+hex_rva(read.via);
        out+="->";
        out+=read.kind==PrefixRead::Address ? "addr" : ZydisMnemonicGetString(read.mnemonic);
        out+="("+std::string(ZydisRegisterGetString(read.reg))+")@+0x"+hex_rva(read.ip);
    };
    for (unsigned i=0;i<24 && at!=last && live[id]==mask;++i) {
        // Keep the first dozen checks available to later copies.
        auto &left=i<12 ? remaining : work.extra;
        if (!left) break;
        --left;
        const auto next=at->ip+at->length;
        ++at;
        if (at->ip!=next || next>=*range.end || at->length>*range.end-next || at->interrupt ||
            !intel_decoder().read_data(image.at(next,true),ins,v) || ins.length!=at->length) break;
        EntryReads::Registers regs;
        if (!scan.inspect(image,*at,live,ins,v,&regs)) break;
        for (unsigned n=0;n<regs.count;++n) {
            const auto &use=regs.uses[n];
            if (use.id!=id || !explicit_use(ins,v,use) || (x>=0 && mask!=15 && use.mask!=mask)) continue;
            PrefixRead read;
            read.consider(*at,ins,v,use);
            if (read.kind<=PrefixRead::Store) continue;
            append(read);
            return;
        }
        if (outside_transfer(*at,ins,v,range)) {
            // Several distinct inputs can reach the same transfer.
            // Decode the target prefix only once for the group.
            if (work.transfer!=at->ip) {
                if (!work.child_left) return;
                const auto inputs=EntryReads(false).initial();
                if (!inputs[id] && (!inputs[original] || live[original]!=mask)) return;
                work.transfer=at->ip;
                work.child={};
                forwarded_reads(image,*at,inputs,work.child,work.child_left,true);
            }
            for (auto reg:{id,original}) {
                if (reg>=work.child.size() || live[reg]!=mask) continue;
                const auto &use=work.child[reg];
                if (use.kind<=PrefixRead::Store || (use.mask&~mask) ||
                    (x>=0 && mask!=15 && use.mask!=mask)) continue;
                append(use);
                return;
            }
        }
        if (at->flow!=Flow::Next) break;
    }
}

// An untouched register at a call isn't a read. Look for an actual
// consumer in the straight-line prefix of a verified direct target.
// Never import its stack coordinates, arity, or post-call effects.
static void forwarded_reads(const Image &image,const Op &transfer,EntryReads::Live live,
                            std::array<PrefixRead,20> &used,unsigned &left,bool explicit_only) {
    EntryReads child(false);
    live.basic_leaf=false;
    const auto full=child.initial();
    bool any=false;
    for (unsigned id=0;id<used.size();++id) {
        if (used[id].kind || live[id]!=full[id]) live[id]=0;
        any|=live[id]!=0;
    }
    if (!any) return;
    const auto target=transfer.target;
    const auto piece=image.runtime_piece(target);
    if (!piece || piece->entry!=target || piece->begin!=target || piece->end<=target ||
        image.go_code(target) || image.vectorcall_entry(target)) return;
    const auto length=std::min(piece->end-target,256u);
    if (!image.readonly_section(target,length,true) || !image.contiguous_code(target,length)) return;
    auto bytes=image.at(target,true);
    if (bytes.size()<length) return;
    bytes=bytes.first(length);
    for (unsigned offset=0;offset<length && left;) {
        --left;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
        if (!intel_decoder().read_data(bytes.subspan(offset),ins,v) || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE ||
            terminal_instruction(ins,image.pe.subsystem) || ins.meta.category==ZYDIS_CATEGORY_INTERRUPT) break;
        const Op op{target+offset,missing,ins.length};
        EntryReads::Registers regs;
        if (!child.inspect(image,op,live,ins,v,&regs)) break;
        for (unsigned n=0;n<regs.count;++n) {
            const auto &use=regs.uses[n];
            if (use.live==use.mask && (!explicit_only || explicit_use(ins,v,use)))
                used[use.id].consider(op,ins,v,use,transfer.ip);
        }
        offset+=ins.length;
    }
}

static std::string entry_read_note(const FlowAnalysis &g,const Image &image,FlowRange range) {
    auto result=closed_entry_reads(g,image,range);
    const auto &code=g.code;
    if (!result.empty() || !range.end || image.sysv_abi() || !windows_user_subsystem(image.pe.subsystem) ||
        code.ops.empty() || code.overlapping || !g.cfg->entries.empty() || code.ops.front().ip!=range.start ||
        image.go_code(range.start) || image.vectorcall_entry(range.start)) return result;
    const auto piece=image.runtime_piece(range.start);
    if (!piece || piece->entry!=range.start || piece->begin!=range.start || piece->entry_end!=*range.end) return {};

    EntryReads reads(false);
    std::array<PrefixRead,20> used{};
    // Visit each block once, along one actual predecessor chain. Do not
    // combine different incoming bytes or carry facts through a call.
    struct Path { unsigned block; EntryReads::Live live; unsigned frame_copies; };
    std::array<Path,16> paths;
    paths[0]={0,reads.initial(),0};
    unsigned count=1,left=128,helper=32;
    for (unsigned p=0;p<count && left;++p) {
        auto [id,live,frames]=paths[p];
        const auto &block=g.cfg->blocks[id];
        unsigned i=block.first;
        for (;i<=block.last && left;++i) {
            --left;
            const auto &op=code.ops[i];
            if (op.interrupt || op.ip>=*range.end || op.length>*range.end-op.ip) break;
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
            if (!intel_decoder().read_data(image.at(op.ip,true),ins,v) || ins.length!=op.length) break;
            EntryReads::Registers regs;
            regs.frame_copies=frames;
            const auto direct=reads.direct.size,extra=reads.extra.size;
            if (!reads.inspect(image,op,live,ins,v,&regs)) {
                reads.direct.size=direct;
                reads.extra.size=extra;
                break;
            }
            for (unsigned n=0;n<regs.count;++n) {
                const auto &use=regs.uses[n];
                used[use.id].consider(op,ins,v,use);
            }
            frames=EntryReads::frame_copies(ins,v,frames);
            if (helper && outside_transfer(op,ins,v,range))
                forwarded_reads(image,op,live,used,helper);
            if (op.stops() && op.flow!=Flow::Jump) break;
            if (op.flow==Flow::Call) break;
        }
        if (i<=block.last || !left || count==paths.size()) continue;
        auto add=[&](unsigned next) {
            if (next!=missing && count<paths.size() &&
                std::none_of(paths.begin(),paths.begin()+count,[&](const Path &v){return v.block==next;}))
                paths[count++]={next,live,frames};
        };
        const auto flow=code.ops[block.last].flow;
        if (flow==Flow::Conditional) {
            BranchDecision decision;
            branch_writers(g,image,id,block.last,range.start,1,&decision);
            if (decision.taken!=true) add(block.fall);
            if (decision.taken!=false) add(block.taken);
        } else add(flow==Flow::Jump ? block.taken : block.fall);
    }
    CopyUses follow;
    auto append=[&](const PrefixRead &read) {
        read.append(result);
        if (read.kind==PrefixRead::Copy && read.via==missing && read.live==read.mask)
            append_copy_use(result,g,image,read.ip,range,follow,&read);
    };
    for (auto id:reads.gprs) append(used[id]);
    for (unsigned i=0;i<reads.vectors;++i) append(used[16+i]);
    StackWork work{256,0};
    unsigned reported=0;
    struct Slot { std::int64_t offset; EntryReads::Load load; };
    std::array<Slot,8> slots;
    for (unsigned i=0;i<reads.load_count() && work.primary && reported<slots.size();++i) {
        const auto &load=reads.load(i);
        const auto origin=stack_predecessors(g,image,range.start,load.ip,{0,load.bits,0},work);
        if (!origin || origin->incoming.empty() || origin->assumes_call_frame) continue;
        const auto at=origin->incoming_address;
        if (at<40 || std::any_of(slots.begin(),slots.begin()+reported,[&](const Slot &v){return v.offset==at;}))
            continue;
        slots[reported++]={at,load};
    }
    auto found=std::span(slots).first(reported);
    std::ranges::sort(found,{},&Slot::offset);
    for (const auto &[at,load]:found) {
        const auto [ip,bits,mnemonic,floating]=load;
        PrefixRead::separate(result);
        result+="slot"+std::to_string(at/8);
        if (at%8) result+="+"+std::to_string(at%8);
        result+=':';
        result+=ZydisMnemonicGetString(mnemonic);
        if (!floating && mnemonic!=ZYDIS_MNEMONIC_MOVSS && mnemonic!=ZYDIS_MNEMONIC_MOVSD &&
            mnemonic!=ZYDIS_MNEMONIC_VMOVSS && mnemonic!=ZYDIS_MNEMONIC_VMOVSD)
            result+=std::to_string(bits);
        result+="@+0x"+hex_rva(ip);
        append_copy_use(result,g,image,ip,range,follow);
    }
    return result;
}

enum class StoreUse { Linked, Nested, Requested, BlockOnly };

// Resolve the register at the store. The prefix may itself end in a
// stack load, e.g. a copy from an argument home into a local variable.
bool store_input(const FlowAnalysis &g,const Image &image,std::uint32_t entry,StackOrigin::Store &store,
                 StackWork &work,OriginAssumptions &assumptions,std::vector<NativeLine> &inputs,
                 StoreUse use=StoreUse::Linked) {
    auto &remaining=use==StoreUse::Nested ? work.primary : work.inputs;
    if (store.literal) return true;
    const bool block_only=use==StoreUse::BlockOnly;
    const bool show_prefix=block_only || use==StoreUse::Requested;
    if (!remaining || (store.reg==ZYDIS_REGISTER_NONE && store.extended.empty())) return false;
    const auto ip=store.line.rva;
    const std::string_view reg=store.extended.empty() ? ZydisRegisterGetString(store.reg) : store.extended;
    auto pos=g.cfg->index_at(ip);
    if (pos==missing) return false;
    OriginHistory prefix(g,image,entry,pos,remaining,true,false,block_only);
    remaining-=static_cast<unsigned>(prefix.path().size());
    pos=prefix.pos;
    auto scan=g.scan();
    scan.xmm_lanes=store.vector_lanes;
    scan.expand_select=false;
    scan.expand_operands=false;
    scan.join_call_inputs=false;
    auto source=origin_query(image,entry,ip,reg,3,prefix.path(),prefix.reached,&scan);
    if (!source.error.empty()) return false;
    auto &rows=source.lines;
    // A store can have a definite producer even if that producer reads
    // untracked memory or has more than one input. Keep only complete
    // writes, never a conditional update or part of a wider register.
    // A possible return at the far end of the chain must not suppress
    // an already established load or copy nearer the requested store.
    const bool prior_call=scan.possible_return && rows.size()==1;
    if (source.limited || scan.needs_operand_paths || (scan.uncertain && !scan.stack_read && !prior_call)) {
        if (!show_prefix || !scan.defined_prefix || scan.defined_prefix>rows.size()) return false;
        rows.resize(scan.defined_prefix);
        scan.uncertain=true;
        scan.stack_read.reset();
        scan.possible_return=false;
    }
    if (scan.possible_return) {
        if (rows.size()!=1) return false;
        // The call precedes this save, but it need not define the register.
        store.line.text+=" ; after +0x"+hex_rva(rows.front().rva);
        rows.front().text.insert(0,"prior: ");
        inputs.push_back(std::move(rows.front()));
        assumptions.merge(scan.assumptions);
        return false;
    }
    // The linear prefix can end at a join even when a single definition
    // dominates every incoming arm. Continue at that instruction, not
    // at the later store, and share the same work and display limits.
    while (!block_only && !scan.stack_read && !scan.uncertain && !scan.pending.empty() && !prefix.reached && remaining && !prefix.exhausted) {
        auto defs=origin_definitions(*g.cfg,g.origin,image,pos,entry,scan.pending,true,remaining);
        if (defs.unknown || defs.bounded || defs.lines.empty()) break;
        if (scan.pending_bounds) for (auto &row:defs.lines) row.needs_array_bounds=true;
        if (defs.lines.size()>1) {
            // This is the complete set of possible last writers of
            // the stored GPR. Its address is not a unique value. Keep
            // alternatives separate from links in a linear copy chain.
            if (use!=StoreUse::Requested || !rows.empty() || store.vector_lanes ||
                defs.lines.size()>4 || defs.incoming) break;
            store.line.text+=" ; "+std::to_string(defs.lines.size())+" possible inputs";
            for (auto &row:defs.lines) {
                row.text.insert(0,"input: ");
                inputs.push_back(std::move(row));
            }
            assumptions.merge(scan.assumptions);
            assumptions.merge(defs.assumptions);
            return false;
        }
        if (defs.incoming) {
            auto &line=rows.empty() ? store.line : rows.back();
            line.text+=(scan.pending_base ? " ; base: " : " ; ")+defs.lines.front().text;
            line.needs_array_bounds|=defs.lines.front().needs_array_bounds;
            assumptions.merge(defs.assumptions);
            scan.pending={};
            if (rows.empty()) {assumptions.merge(scan.assumptions); return true;}
            break;
        }
        if (!remaining || rows.size()>=3 || scan.needs_stack_path || !scan.xmm_pending.empty()) break;
        const auto writer=defs.lines.front().rva;
        if (writer==ip || std::ranges::any_of(rows,[&](const NativeLine &line){return line.rva==writer;})) break;
        pos=g.cfg->index_at(writer);
        if (pos==missing) break;
        // Recheck width, implicit writes and the source operand using
        // the same interpretation as for a write in the current block.
        --remaining;
        auto prior=g.scan();
        prior.expand_select=prior.expand_operands=prior.join_call_inputs=false;
        const std::array path{writer};
        auto one=origin_query(image,entry,writer,scan.pending,1,path,false,&prior);
        if (!one.error.empty() || one.limited || one.lines.size()!=1 || one.lines.front().rva!=writer ||
            prior.possible_return || prior.needs_operand_paths ||
            (prior.uncertain && !prior.stack_read && (!show_prefix || !prior.defined_prefix))) break;
        if (scan.pending_base) one.lines.front().text.insert(0,"base: ");
        one.lines.front().needs_array_bounds|=defs.lines.front().needs_array_bounds;
        rows.push_back(std::move(one.lines.front()));
        prior.assumptions.merge(defs.assumptions);
        prior.assumptions.merge(scan.assumptions);
        if (prior.stack_read) prior.stack_read->row=static_cast<unsigned>(rows.size()-1);
        scan=std::move(prior);
    }
    if (rows.empty()) return false;
    assumptions.merge(scan.assumptions);
    if (rows.size()==1 && rows.front().text.starts_with("entry ")) {
        store.line.text+=" ; "+rows.front().text;
        return true;
    }
    bool complete=!scan.uncertain && scan.pending.empty() && scan.xmm_pending.empty() && !scan.needs_stack_path;
    std::vector<NativeLine> earlier;
    if (!block_only && use!=StoreUse::Nested && scan.stack_read && scan.stack_read->row+1==rows.size() && work.primary) {
        auto prior=stack_predecessors(g,image,entry,rows.back().rva,*scan.stack_read,work);
        if (prior && !prior->incoming.empty()) {
            rows.back().text+=prior->incoming;
            assumptions.call_frame|=prior->assumes_call_frame;
            complete=true;
        } else if (prior && prior->stores.size()==1 && prior->stores.front().line.rva!=ip) {
            auto &copy=prior->stores.front();
            rows.back().text+=" ; stack from +0x"+hex_rva(copy.line.rva);
            assumptions.call_frame|=prior->assumes_call_frame;
            complete=store_input(g,image,entry,copy,work,assumptions,earlier,StoreUse::Nested);
            earlier.insert(earlier.begin(),std::move(copy.line));
        }
    }
    store.line.text+=" ; from +0x"+hex_rva(rows.front().rva);
    for (auto &row:rows) {
        if (!row.text.starts_with("stack store: "))
            row.text.insert(0,row.text.starts_with("base: ") ? "input " : "input: ");
        inputs.push_back(std::move(row));
    }
    for (auto &row:earlier) inputs.push_back(std::move(row));
    return complete;
}

// One budget per explicit query. Resolve operands at the instruction
// reading them, even when the value is later passed to another block.
class OriginInputs final : public OriginScan::JoinedInputs {
    const FlowAnalysis &g;
    const Image &image;
    std::uint32_t entry;
    unsigned slice,work,display=16;
    StackWork stack_work;
public:
    OriginInputs(const FlowAnalysis &g,const Image &image,std::uint32_t entry):
        g(g),image(image),entry(entry),slice(origin_join_work(*g.cfg)),
        work(std::min(65536u,2*slice)),stack_work(StackWork::for_origin(g)) {}
    unsigned definitions(std::uint32_t use,std::string_view reg,unsigned room,
                         std::vector<NativeLine> &rows,OriginAssumptions &assumptions) override {
        if (!work || !display) return 0;
        const auto pos=g.cfg->index_at(use);
        if (pos==missing) return 0;
        // One SSA walk per requested input, charged to the same pool
        // across all contributing writers or vector lanes.
        unsigned available=std::min(work,slice);
        work-=available;
        auto defs=origin_definitions(*g.cfg,g.origin,image,pos,entry,reg,true,available);
        work+=available;
        if (defs.unknown || defs.bounded || defs.lines.empty() ||
            defs.lines.size()>std::min({room,display,4u})) return 0;
        const auto count=defs.lines.size();
        if (count==1 && !defs.incoming && work && display>1 && room>1) {
            // A dominating saved argument can often be linked straight to
            // entry. Never attach a reference without its corresponding rows.
            std::vector<DeferredLoad> loads;
            auto extended=defs;
            auto extra=joined_inputs(g,image,entry,reg,extended,work,loads,0);
            if (extra.size()+count<=std::min(room,display)) {
                defs=std::move(extended);
                for (auto &row:extra) {
                    row.text.insert(0,"input: ");
                    defs.lines.push_back(std::move(row));
                }
            }
        }
        display-=static_cast<unsigned>(defs.lines.size());
        assumptions.merge(defs.assumptions);
        rows=std::move(defs.lines);
        return static_cast<unsigned>(count);
    }
    bool stack(std::uint32_t use,const OriginScan::StackRead &read,unsigned room,std::string &note,
               std::vector<NativeLine> &rows,OriginAssumptions &assumptions,bool &unknown) override {
        if (!stack_work.primary || !display) return false;
        auto source=stack_predecessors(g,image,entry,use,read,stack_work);
        if (!source || source->stores.size()>std::min(room,display)) return false;
        assumptions.call_frame|=source->assumes_call_frame;
        note+=source->incoming;
        auto left=std::min(room,display)-static_cast<unsigned>(source->stores.size());
        std::vector<NativeLine> inputs;
        for (auto &store:source->stores) {
            if (&store!=source->stores.data()) note+=", ";
            else note+=source->stores.size()>1 ? " ; possible stores " : " ; stack from ";
            note+="+0x"+hex_rva(store.line.rva);
            if (!store.literal) {
                auto copy=store;
                std::vector<NativeLine> prior;
                const auto use_kind=source->stores.size()==1 ? StoreUse::Requested : StoreUse::Linked;
                if (!stack_work.inputs || !store_input(g,image,entry,copy,stack_work,assumptions,prior,use_kind))
                    unknown=true;
                if (prior.size()<=left) {
                    store=std::move(copy);
                    for (auto &row:prior) inputs.push_back(std::move(row));
                    left-=static_cast<unsigned>(prior.size());
                } else unknown=true;
            }
            rows.push_back(std::move(store.line));
        }
        display-=static_cast<unsigned>(source->stores.size()+inputs.size());
        for (auto &row:inputs) rows.push_back(std::move(row));
        return true;
    }
};

// Establish RBP relative to RSP before the instruction at index first.
// Back edges must also agree with this relation. No slot contents are
// propagated by this walk.
static std::optional<BaseRelation> frame_relation_before(const FlowAnalysis &g,const Image &image,
        std::uint32_t entry,unsigned first,unsigned &remaining) {
    const auto ops=std::span(g.code.ops);
    // Bound work by the relevant predecessors. A large, unrelated
    // successor region should neither block this query nor grow its cache.
    if (g.frame_relations.empty() && g.cfg->blocks.size()<=4096) g.frame_relations.resize(g.cfg->blocks.size());
    BaseRelation base;
    std::unordered_map<unsigned,std::int64_t> seen;
    std::vector<unsigned> todo;
    unsigned edges=1024;
    auto check=[&](unsigned id,unsigned end,std::int64_t adjustment) {
        const auto begin=g.cfg->blocks[id].first;
        if (end-begin>remaining) return false;
        remaining-=end-begin;
        BaseRelation prefix;
        auto &part=!g.frame_relations.empty() && end==g.cfg->blocks[id].last+1 ? g.frame_relations[id] : prefix;
        if (part.step==BaseRelation::Step::Unseen)
            part.step=part.scan(image,ops.subspan(begin,end-begin),g.origin);
        if (part.step==BaseRelation::Step::Unknown) return false;
        base.assumes_call_frame|=part.assumes_call_frame;
        base.lower_bound|=part.lower_bound;
        const auto delta=adjustment+part.offset;
        if (part.step==BaseRelation::Step::Established) {
            if (base.offset!=INT64_MIN && base.offset!=delta) base.lower_bound=true;
            base.offset=base.offset==INT64_MIN ? delta : std::min(base.offset,delta);
            return true;
        }
        if (ops[begin].ip==entry || g.cfg->predecessors(id).empty()) return false;
        for (auto pred:g.cfg->predecessors(id)) {
            if (!edges) return false;
            --edges;
            const auto [it,fresh]=seen.try_emplace(pred,delta);
            if (fresh) todo.push_back(pred);
            else if (it->second!=delta) {
                base.lower_bound=true;
                if (delta<it->second) {
                    it->second=delta;
                    todo.push_back(pred);
                }
            }
        }
        return true;
    };
    if (!check(g.cfg->owner[first],first,0)) return {};
    for (std::size_t n=0;n<todo.size();++n) {
        const auto id=todo[n];
        if (!check(id,g.cfg->blocks[id].last+1,seen.at(id))) return {};
    }
    if (base.offset==INT64_MIN) return {};
    return base;
}

// For a local spill in a long APX function the frame setup can be far
// outside the value history. Prove just its base relation on all paths
// reaching this suffix. A back edge includes the entire starting block.
static std::optional<StackOrigin> frame_suffix(const FlowAnalysis &g,const Image &image,std::uint32_t entry,
        std::span<const std::uint32_t> path,const OriginScan::StackRead &read,unsigned &remaining,
        StackPortion *portion=nullptr) {
    const auto ops=std::span(g.code.ops);
    unsigned first=missing;
    for (auto n=path.size();n;--n) {
        const auto pos=std::lower_bound(ops.begin(),ops.end(),path[n-1],
            [](const Op &op,std::uint32_t at){ return op.ip<at; });
        if (pos==ops.end() || pos->ip!=path[n-1]) return {};
        if (pos->flow==Flow::Call) { path=path.subspan(n); break; }
        first=static_cast<unsigned>(pos-ops.begin());
    }
    if (first==missing) return {};
    // After alloca or stack alignment, RBP-RSP may have a known
    // minimum but no exact value. Only use it to exclude aliases. Keep
    // the real RSP store and all of its own reaching definitions.
    if (const auto store=frame_store(image,path,read,g.origin)) {
        const auto at=std::lower_bound(ops.begin(),ops.end(),path[store->index],
            [](const Op &op,std::uint32_t pc){return op.ip<pc;});
        if (at!=ops.end() && at->ip==path[store->index]) {
            const auto base=frame_relation_before(g,image,entry,static_cast<unsigned>(at-ops.begin()),remaining);
            if (base && base->offset>=store->minimum) {
                auto origin=stack_path_origin(image,path.first(store->index+1),read,g.origin,INT64_MIN,portion);
                if (origin) {
                    origin->assumes_call_frame=base->assumes_call_frame;
                    return origin;
                }
            }
        }
    }
    if (path.front()==entry) return {};
    const auto base=frame_relation_before(g,image,entry,first,remaining);
    if (!base || base->lower_bound) return {};
    auto origin=stack_path_origin(image,path,read,g.origin,base->offset,portion);
    if (origin) origin->assumes_call_frame=base->assumes_call_frame;
    return origin;
}

static std::optional<StackOrigin> frame_spill(const FlowAnalysis &g,const Image &image,std::uint32_t entry,
        std::uint32_t ip,std::span<const std::uint32_t> path,const OriginScan::StackRead &read,StackPortion &portion) {
    if (g.cfg->has_extra_entry(entry) || !g.code.partial.empty() ||
        g.code.switch_limited || image.go_code(entry)) return {};
    unsigned remaining=4096;
    // A proven frame may predate the last call. Only use its coordinates
    // to combine complete writes on the common, call-free suffix.
    StackPortion suffix;
    if (auto local=frame_suffix(g,image,entry,path,read,remaining,&suffix);local && !suffix.bits) {
        portion=std::move(suffix);
        return local;
    }
    // At a join, every incoming arm must supply the whole requested
    // range. Do not report a single arm when its sibling is unknown.
    const auto first=path.empty() ? ip : path.front();
    const auto id=g.cfg->block_at(first);
    if (first==entry || id==missing || g.code.ops[g.cfg->blocks[id].first].ip!=first) return {};
    const auto parents=g.cfg->predecessors(id);
    std::array<std::uint32_t,128> prior;
    if (path.size()>=prior.size() || parents.size()<2 || parents.size()>4) return {};
    const auto offset=prior.size()-path.size();
    std::copy(path.begin(),path.end(),prior.begin()+offset);
    StackOrigin result;
    for (auto parent:parents) {
        const auto &b=g.cfg->blocks[parent];
        const auto count=std::min<std::size_t>(offset,b.last-b.first+1);
        for (unsigned n=0;n<count;++n) prior[offset-n-1]=g.code.ops[b.last-n].ip;
        auto source=frame_suffix(g,image,entry,std::span(prior).subspan(offset-count),read,remaining);
        if (!source || source->stores.size()!=1) return {};
        auto &store=source->stores.front();
        if (std::ranges::any_of(result.stores,[&](const auto &other){return store.line.rva==other.line.rva;})) return {};
        result.assumes_call_frame|=source->assumes_call_frame;
        result.stores.push_back(std::move(store));
    }
    std::ranges::sort(result.stores,{},[](const auto &store){return store.line.rva;});
    return result;
}

struct FieldInputs { std::size_t first,end; };

// Two fields may read from the same address calculation, or even
// copy the very same register. Keep the first full chain and link
// later copies to it. Never fold alternatives or match by address
// alone: two slices of a register can have different entry widths.
static void share_field_inputs(std::vector<NativeLine> &lines,std::span<const FieldInputs> chains) {
    const auto same=OriginScan::same_line;
    // Later removals do not change the positions of earlier chains.
    for (auto n=chains.size();n>1;--n) {
        const auto [first,end]=chains[n-1];
        auto cut=end;
        for (const auto &prior:chains.first(n-1)) {
            auto a=end,b=prior.end;
            while (a>first && b>prior.first && same(lines[a-1],lines[b-1])) {--a; --b;}
            cut=std::min(cut,a);
        }
        if (cut==end) continue;
        const auto &source=lines[cut];
        if (std::ranges::any_of(lines,[&](const auto &line) {
                return line.rva==source.rva && !same(line,source);
            })) continue;
        // A complete repeat already has a from/after address on the
        // store. A shared tail needs an explicit link from its own use.
        if (cut>first) {
            auto &use=lines[cut-1].text;
            const auto address="+0x"+hex_rva(source.rva);
            if (source.text.starts_with("input base: ")) use+=" ; base from "+address;
            else if (source.text.starts_with("stack store: ")) {
                if (!use.ends_with(" ; stack from "+address)) use+=" ; stack from "+address;
            } else if (source.text.starts_with("input: ") && !source.text.starts_with("input: entry "))
                use+=" ; from "+address;
            else continue;
        }
        lines.erase(lines.begin()+cut,lines.begin()+end);
    }
}

// Each disjoint field can have several possible register inputs of its
// own. Keep them beside the corresponding write, sharing the same work
// budget for the whole word. Apply pagination after building the proof.
static void append_stack_fields(const FlowAnalysis &g,const Image &image,std::uint32_t entry,StackOrigin &fields,
                                NativeAnswer &out,unsigned limit,bool entry_known,bool walk) {
    const auto use=!walk || !entry_known || !g.cfg->entries.empty() ? StoreUse::BlockOnly : StoreUse::Requested;
    OriginAssumptions assumptions{.call_frame=fields.assumes_call_frame};
    StackWork work;
    std::vector<NativeLine> inputs;
    std::array<FieldInputs,8> chains;
    unsigned count=0;
    bool unresolved=false;
    for (auto &store:fields.stores) {
        if (!store.literal && (g.code.overlapping || g.code.resume ||
            !store_input(g,image,entry,store,work,assumptions,inputs,use))) unresolved=true;
        out.lines.push_back(std::move(store.line));
        if (!inputs.empty() && !out.lines.back().text.ends_with(" possible inputs"))
            chains[count++]={out.lines.size(),out.lines.size()+inputs.size()};
        for (auto &row:inputs) out.lines.push_back(std::move(row));
        inputs.clear();
    }
    share_field_inputs(out.lines,std::span(chains).first(count));
    if (unresolved) out.scope+="; earlier source unresolved";
    assumptions.note(out,image);
    if (out.lines.size()>limit) {
        out.lines.resize(limit);
        out.limited=true;
    }
}

// An explicit frame operand is read before the selected instruction.
// Never treat the current CALL, PUSH or store as a reaching definition.
NativeAnswer stack_evidence(const FlowAnalysis &g,const Image &image,std::uint32_t entry,std::uint32_t ip,
                            std::span<const std::uint32_t> path,std::string_view name,
                            unsigned limit,bool entry_known,bool walk) {
    NativeAnswer result;
    auto read=stack_operand(name);
    if (!read) {
        result.error="expected mem8, mem16, mem32 or mem64 with [rsp+offset] or [rbp+offset]";
        return result;
    }
    result.scope=name;
    StackPortion portion;
    auto source=stack_path_origin(image,path,*read,g.origin,INT64_MIN,&portion);
    auto work=StackWork::for_origin(g);
    if (!source && walk && entry_known && !g.code.overlapping && !g.code.resume) {
        // The frame setup may precede the local history. Resolve the
        // coordinate first so a constant, partial store or SETcc has
        // the same evidence through either register.
        bool assumed=false;
        if (read->base==ZYDIS_REGISTER_RBP && !g.cfg->has_extra_entry(entry) &&
            !g.code.switch_limited && g.code.partial.empty() && !image.go_code(entry)) {
            const auto &ops=g.code.ops;
            const auto pos=std::lower_bound(ops.begin(),ops.end(),ip,
                [](const Op &op,std::uint32_t at){return op.ip<at;});
            if (pos!=ops.end() && pos->ip==ip) {
                unsigned budget=4096;
                const auto base=frame_relation_before(g,image,entry,static_cast<unsigned>(pos-ops.begin()),budget);
                if (base && !base->lower_bound && base->offset+*read->offset>=INT32_MIN &&
                    base->offset+*read->offset<=INT32_MAX) {
                    read->base=ZYDIS_REGISTER_RSP;
                    read->offset=static_cast<std::int32_t>(base->offset+*read->offset);
                    assumed=base->assumes_call_frame;
                    source=stack_path_origin(image,path,*read,g.origin,INT64_MIN,&portion);
                }
            }
        }
        if (!source) source=stack_predecessors(g,image,entry,ip,*read,work);
        if (!source && read->base==ZYDIS_REGISTER_RSP) source=frame_spill(g,image,entry,ip,path,*read,portion);
        if (source) source->assumes_call_frame|=assumed;
    }
    if (!source) {
        result.scope+="; stack value unresolved";
        if (work.truncated) result.scope+="; partial: stack predecessor budget";
        return result;
    }
    if (portion.split) {
        result.scope+="; parts on known predecessor path";
        append_stack_fields(g,image,entry,*source,result,limit,entry_known,walk);
        return result;
    }
    if (source->stores.size()>1) result.scope+="; "+std::to_string(source->stores.size())+" possible stores";
    else result.scope+="; known predecessor path";
    if (portion.bits && portion.bits<read->bits) {
        source->stores.front().line.text.insert(0,"low"+std::to_string(portion.bits)+": ");
        result.scope+="; upper bits unresolved";
    }
    OriginAssumptions assumptions{.call_frame=source->assumes_call_frame};
    if (!source->incoming.empty()) result.lines.push_back({entry,"entry"+source->incoming});
    std::vector<NativeLine> inputs;
    bool unresolved=false;
    const auto use=!walk || !entry_known || !g.cfg->entries.empty() ? StoreUse::BlockOnly :
                   source->stores.size()==1 ? StoreUse::Requested : StoreUse::Linked;
    for (auto &store:source->stores) {
        if (portion.predicate) {
            if (portion.flags && !g.code.overlapping && !g.code.resume) {
                portion.flags->text.insert(0,"flags: ");
                inputs.push_back(std::move(*portion.flags));
            } else if (use!=StoreUse::BlockOnly && !g.code.overlapping && !g.code.resume) {
                // A SETcc can consume different flag producers on the
                // incoming edges, or different bits from separate writers.
                const auto at=std::ranges::lower_bound(g.code.ops,store.line.rva,{},&Op::ip);
                if (at!=g.code.ops.end() && at->ip==store.line.rva) {
                    const unsigned pos=static_cast<unsigned>(at-g.code.ops.begin());
                    BranchDecision proof;
                    auto flags=branch_writers(g,image,g.cfg->owner[pos],pos,entry,4,&proof);
                    unresolved=!proof.complete_flags;
                    for (auto &line:flags.lines) {
                        line.text.insert(0,"flags: ");
                        inputs.push_back(std::move(line));
                    }
                } else unresolved=true;
            } else unresolved=true;
        } else if (!store.literal && (g.code.overlapping || g.code.resume ||
            !store_input(g,image,entry,store,work,assumptions,inputs,use))) unresolved=true;
        result.lines.push_back(std::move(store.line));
    }
    if (!inputs.empty()) {
        // A shared base or register may supply every arm. Keep its row
        // once without rescanning the full list of alternative stores.
        result.lines.reserve(result.lines.size()+inputs.size());
        using Row=std::tuple<std::uint32_t,std::uint32_t,std::string_view,bool>;
        const auto key=[](const NativeLine &line) {
            return Row{line.rva,line.reader_entry,line.text,line.needs_array_bounds};
        };
        std::set<Row> shown;
        for (const auto &row:result.lines) shown.emplace(key(row));
        for (auto &row:inputs) {
            if (shown.contains(key(row))) continue;
            shown.emplace(key(result.lines.emplace_back(std::move(row))));
        }
    }
    if (unresolved) result.scope+="; earlier source unresolved";
    assumptions.note(result,image);
    if (result.lines.size()>limit) {
        result.lines.resize(limit);
        result.limited=true;
    }
    return result;
}

// A read can share all or part of a previously shown set of stores.
// These indices refer only to rows in this answer. Finish every input
// proof and charge it before compacting the display, including on a hit.
struct StoreGroups {
    struct Shown {
        const OriginScan::StackRead *read;
        unsigned ordinal,count;
        std::size_t row,raw;
    };
    std::unordered_map<std::uint32_t,Shown> shown;
    void render(const NativeAnswer &out,const OriginScan::StackRead &read,std::span<const std::size_t> raw,
                std::vector<NativeLine> &rows,bool wide,std::string &note) {
        // A stack proof normalizes writes by address. Distinct byte
        // ranges of a wider store must still keep their own labels.
        const auto count=static_cast<unsigned>(rows.size());
        std::vector<std::uint32_t> shared;
        std::size_t used=0;
        for (unsigned i=0;i<count;++i) {
            auto &row=rows[i];
            const auto [it,fresh]=shown.try_emplace(row.rva,Shown{&read,i,count,out.lines.size()+used,raw[i]});
            const auto &saved=it->second;
            if (wide && !fresh && saved.row<out.lines.size() && saved.raw==raw[i] &&
                saved.read->bits==read.bits && saved.read->byte==read.byte && saved.read->vector_load==read.vector_load) {
                const auto &old=out.lines[saved.row];
                if (old.reader_entry==row.reader_entry && old.needs_array_bounds==row.needs_array_bounds &&
                    (old.text==row.text || (raw[i]==row.text.size() && old.text.starts_with(row.text)))) {
                    shared.push_back(row.rva);
                    continue;
                }
            }
            if (used!=i) rows[used]=std::move(row);
            ++used;
        }
        rows.resize(used);
        if (!wide) return;
        if (!used && !shared.empty()) {
            const auto &base=shown.at(shared.front());
            unsigned index=base.ordinal;
            for (auto rva:shared) {
                const auto &link=shown.at(rva);
                if (link.read!=base.read || link.ordinal!=index) break;
                ++index;
            }
            const auto previous=out.lines[base.read->row].rva;
            if (previous!=out.lines[read.row].rva && index-base.ordinal==count && index==base.count) {
                note+=base.ordinal ? " ; last "+std::to_string(count)+" stores of " : " ; same stores as ";
                note+="+0x"+hex_rva(previous);
                return;
            }
        }
        note+=" ; "+std::to_string(count)+" possible stores";
        if (!shared.empty()) {
            note+=used ? " incl " : " ";
            for (auto rva:shared) note+="+0x"+hex_rva(rva)+",";
            note.pop_back();
        }
    }
};

void joined_stack(const FlowAnalysis &g,const Image &image,std::uint32_t entry,std::span<DeferredLoad> loads,
                  NativeAnswer &out,unsigned limit,bool missing_base) {
    auto work=StackWork::for_origin(g);
    unsigned room=8;
    StoreGroups groups;
    bool unresolved=false;
    for (auto &load:loads) {
        const auto &read=load.read;
        if (read.row>=out.lines.size()) break;
        if (!work.primary) { work.truncated=true; break; }
        const auto ip=load.links.empty() ? out.lines[read.row].rva : load.links.back().rva;
        auto source=stack_predecessors(g,image,entry,ip,read,work);
        if (!source) continue;
        if (!load.links.empty() && source->stores.size()>room) { unresolved=true; continue; }
        std::vector<NativeLine> extra;
        auto add=[&](NativeLine &row) {
            // A loop can feed a value back into the same slot. Reuse the
            // instruction already shown, retaining different byte labels.
            auto same=[&](const NativeLine &line) {
                if (row.rva!=line.rva || row.reader_entry!=line.reader_entry ||
                    row.needs_array_bounds!=line.needs_array_bounds) return false;
                std::string_view text=row.text;
                if (text.starts_with("input: ")) text.remove_prefix(7);
                else if (text.starts_with("input base: ")) text.remove_prefix(6);
                return line.text==row.text || line.text==text;
            };
            if (std::ranges::none_of(extra,same) && std::ranges::none_of(out.lines,same))
                extra.push_back(std::move(row));
        };
        auto note=std::move(source->incoming);
        // A direct query can have many competing stores. Report every
        // reaching store in RVA order. Pagination is applied to the final
        // answer, and the small display budget only limits prior inputs.
        const bool wide=load.links.empty() && source->stores.size()>room;
        if (!wide) for (const auto &store:source->stores) {
            note+=note.empty() ? (source->stores.size()==1 ? " ; stack from " : " ; possible stores ") : ", ";
            note+="+0x"+hex_rva(store.line.rva);
        }
        if (!load.links.empty()) {
            load.links.back().text+=note;
            note=std::move(load.reference);
            for (auto &row:load.links) add(row);
        }
        auto assumptions=load.assumptions;
        assumptions.call_frame|=source->assumes_call_frame;
        bool unknown=false;
        // A deeper input chain must never crowd another possible store
        // out of the answer. Keep the complete set of stores together.
        std::vector<NativeLine> inputs;
        const bool track=loads.size()>1 && load.links.empty();
        std::vector<std::size_t> raw;
        if (track) raw.reserve(source->stores.size());
        for (auto &store:source->stores) {
            if (track) raw.push_back(store.line.text.size());
            if (wide) {
                if (!store.literal) {
                    auto copy=store;
                    std::vector<NativeLine> prior;
                    if (!store_input(g,image,entry,copy,work,assumptions,prior) || !prior.empty()) unknown=true;
                    else store=std::move(copy);
                }
                extra.push_back(std::move(store.line));
            } else {
                if (!store_input(g,image,entry,store,work,assumptions,inputs)) unknown=true;
                add(store.line);
            }
        }
        if (!wide && (extra.size()>room || out.lines.size()+extra.size()>limit)) continue;
        if (track && raw.size()==extra.size()) groups.render(out,read,raw,extra,wide,note);
        else if (wide) note+=" ; "+std::to_string(source->stores.size())+" possible stores";
        for (auto &input:inputs) {
            add(input);
            if (extra.size()>room || out.lines.size()+extra.size()>limit) {
                extra.pop_back();
                unknown=true;
                break;
            }
        }
        if (!wide) room-=static_cast<unsigned>(extra.size());
        out.lines[read.row].text+=note;
        for (auto &row:extra) {
            if (out.lines.size()>=limit) {out.limited=true; break;}
            out.lines.push_back(std::move(row));
        }
        if (missing_base) out.scope="stack definitions at control-flow join";
        constexpr std::string_view missing_stack="; stack value unresolved";
        if (out.scope.ends_with(missing_stack)) {
            out.scope.resize(out.scope.size()-missing_stack.size());
            constexpr std::string_view local="known predecessor path";
            if (out.scope.starts_with(local)) out.scope.replace(0,local.size(),"stack definitions at control-flow join");
        }
        assumptions.note(out,image);
        unresolved|=unknown;
    }
    if (work.truncated) out.scope+="; partial: stack predecessor budget";
    if (unresolved && out.scope.find("sources unresolved")==out.scope.npos) out.scope+="; earlier source unresolved";
}
} // namespace
struct FlowSession::State {
    const Image &image;
    GpuMode mode;
    Predecoder predecoder;
    BatchListings listings;
    OriginCache origin;
    std::list<FunctionView> functions;
    // A handler graph never replaces or certifies the normal listing.
    std::unique_ptr<FunctionView> handlers;
    bool table_view=false;
    FlowAnalysis *secondary_graph(FlowRange,std::span<const std::uint32_t> entries,bool slots,
                                  const ExceptionPaths *paths);
    // Bound a session's state cache to one summary. No flow views or
    // instruction contexts are retained when the request changes.
    std::optional<FlowRange> state_range;
    std::optional<ResumeSummary> summary;
    std::vector<ResumeChild> children;
    // Projections serve calls, assembly and local predecessor walks.
    // Keep them separate from complete listings used to certify
    // reachability, select cases and replay full bodies.
    enum class Projection { Display, Predecessors };
    std::list<FunctionView> projected;
    std::array<std::optional<FlowRange>,64> evicted{};
    std::size_t next_evicted=0;
    LargeBodyPages body_pages;
    State(const Image &i, GpuMode m) : image(i), mode(m) {}
    FunctionView *find_function(FlowRange selected);
    FunctionView &function_for(FlowRange selected);
    FunctionView &view_for(FlowRange range,const FunctionCode *recent,Projection view=Projection::Display);
    FlowAnalysis &control_flow(FlowRange range,const FunctionCode *recent,const ExceptionPaths *paths) {
        auto &fn=view_for(range,recent,Projection::Predecessors);
        if (!fn.graph) {
            auto plan=fn.basis.lock();
            if (!plan || (paths && paths->trusted() && !paths->paths.empty() && !plan->exceptions))
                plan=std::make_shared<FunctionCFG>(fn.code,paths ? paths->graph_edges() : nullptr,range);
            fn.graph=std::make_unique<FlowAnalysis>(fn.code,origin,std::move(plan));
            trim();
        }
        return *fn.graph;
    }
    void trim();
    void hints(gpu::Device &device, std::vector<std::uint8_t> &bytes, std::vector<std::uint8_t> &out) {
        if (!bytes.empty() && !predecoder.run(device, bytes, out) && mode == GpuMode::On)
            throw std::runtime_error("GPU instruction decoding failed");
    }
};
FlowSession::FlowSession(const Image &i, GpuMode m) : state(std::make_unique<State>(i, m)) {}
FlowSession::~FlowSession() = default;

NativeAnswer FlowSession::assembly_batch(const std::vector<BatchFunction> &functions, unsigned limit, unsigned skip) {
    auto &s = *state;
    NativeAnswer out;
    out.functions.resize(functions.size());
    std::vector<std::shared_ptr<const CachedAssembly>> cached(functions.size());
    // Session lookups are serialized. Existing full listings stay resident
    // throughout this batch, including while workers format their pages.
    std::vector<const Code *> decoded(functions.size());
    // Different call sites and labels can name the same runtime function.
    // Decode and format it once, then return a row for each original address.
    std::unordered_map<std::uint64_t, std::size_t> unique;
    std::vector<std::size_t> source(functions.size());
    for (std::size_t i = 0; i < functions.size(); ++i) {
        source[i] = i;
        if (const auto &range = functions[i].range) {
            const auto [it, first] = unique.emplace(range_key(*range), i);
            source[i] = it->second;
            if (first) {
                if (range->end)
                    if (auto *fn=s.find_function(*range)) decoded[i]=&fn->code;
                if (!decoded[i]) cached[i]=s.listings.find(*range);
            }
        }
    }
    std::future<void> previous;
    gpu::Device *accelerator = nullptr;
    bool device_checked = false;
    // A medium request can fit in one staging buffer. Split it just once so
    // host formatting of the first half can overlap the second dispatch.
    const auto entries_per_slice = std::max<std::size_t>(32, (functions.size() + 1) / 2);
    for (std::size_t first = 0; first < functions.size();) {
        std::vector<std::uint8_t> input;
        struct Slice {
            std::size_t offset, staged;
            std::span<const std::uint8_t> bytes;
            bool contiguous;
        };
        std::vector<Slice> slices;
        std::size_t total = 0, last = first, staged_functions = 0, cached_rows = 0;
        for (; last < functions.size() && total < (4u << 20) &&
               (!accelerator || last - first < entries_per_slice); ++last) {
            const auto &r = functions[last].range;
            if (source[last] != last) {
                slices.push_back({});
                continue;
            }
            if (cached[last] || decoded[last]) {
                const auto rows = decoded[last] ? decoded[last]->ops.size() : cached[last]->count;
                cached_rows += std::min<std::size_t>(limit, rows - std::min<std::size_t>(skip, rows));
                slices.push_back({});
                continue;
            }
            const auto bytes = r ? extent(s.image, *r, 65536) : std::span<const std::uint8_t>{};
            const bool contiguous = r && s.image.contiguous_code(r->start, bytes.size());
            const auto n = contiguous ? std::min<std::size_t>(bytes.size(), r->end ? 4096u * 15u : 2048u) : 0;
            if (n && !device_checked) {
                accelerator = gpu::Device::get(s.mode, false);
                device_checked = true;
            }
            slices.push_back({total, n, bytes, contiguous});
            if (n) ++staged_functions;
            total += n;
        }
        std::vector<std::uint8_t> hints, lengths;
        std::vector<cl_uint> counts;
        const bool compact_page = limit <= 64 && staged_functions && total / staged_functions <= 2048;
        // A short host batch can finish before a driver context even opens.
        // Start opening it alongside the CPU if work spills into another
        // staging buffer. Later batches can use the ready device immediately.
        if (staged_functions && !accelerator && s.mode == GpuMode::Auto)
            accelerator = gpu::Device::poll(s.mode, last < functions.size());
        auto *device = total ? accelerator : nullptr;
        if (device) {
            input.reserve(total + 15);
            std::vector<Predecoder::Range> ranges(last - first);
            for (auto i = first; i < last; ++i)
                if (const auto &r = functions[i].range; r && slices[i - first].staged) {
                    const auto &slice = slices[i - first];
                    const auto part = slice.bytes.first(slice.staged);
                    input.insert(input.end(), part.begin(), part.end());
                    ranges[i - first] = {static_cast<cl_uint>(slice.offset), static_cast<cl_uint>(part.size()),
                                         static_cast<cl_uint>(slice.bytes.size()),
                                         unsigned(!r->end) | (windows_user_subsystem(s.image.pe.subsystem) ||
                                             s.image.is_elf() || !s.image.nonreturning_imports().empty() ? 2u : 0u)};
                }
            if (compact_page) {
                NoReturnCalls exits(s.image);
                auto verify=[&](std::size_t i,std::span<const std::uint8_t> marks) {
                    const auto start=functions[first+i].range->start;
                    for (std::size_t at=0;at<marks.size();) {
                        const auto length=marks[at]&15u;
                        if (marks[at]&64u) {
                            if (length<5 || length>marks.size()-at) return false;
                            const auto ip=start+static_cast<std::uint32_t>(at);
                            const auto dest=std::int64_t(ip)+length+xref::detail::signed32(slices[i].bytes.data()+at+length-4);
                            if (dest>=0 && dest<s.image.pe.image_size && exits.stops(ip,static_cast<std::uint32_t>(dest))) return false;
                        }
                        at+=length ? length : 1;
                    }
                    return true;
                };
                if (!s.predecoder.page_batch(*device, input, ranges, counts, lengths,verify) && s.mode == GpuMode::On)
                    throw std::runtime_error("GPU function traversal failed");
            } else
                s.hints(*device, input, hints);
        }
        // Host data belongs to this formatting job. The next GPU dispatch
        // may reuse device scratch immediately while CPU workers format these pages.
        auto format = [&, first, last, total, cached_rows, counts = std::move(counts), lengths = std::move(lengths),
                       hints = std::move(hints), slices = std::move(slices)] {
            DecoderScope coordinator;
            auto analyze = [&](std::size_t i) {
                if (source[i] != i) return;
                const auto &r = functions[i].range;
                NativeAnswer answer;
                if (!r)
                    answer.error = "invalid or unmapped function address";
                else if (decoded[i])
                    answer = assembly_page(s.image, *decoded[i], limit, skip);
                else if (cached[i])
                    answer = cached[i]->page(s.image, limit, skip);
                else {
                    const auto &slice = slices[i - first];
                    AssemblyListing listing;
                    if (!counts.empty() && counts[i - first]) {
                        listing = device_listing(*r, std::span(lengths).subspan(slice.offset, slice.staged), counts[i - first]);
                    } else {
                        const auto local_hints = hints.empty() ? std::span<const std::uint8_t>{} :
                            std::span(hints).subspan(slice.offset, slice.staged);
                        listing = discover(s.image, *r, slice.bytes, local_hints, r->end ? 1u<<20 : 4096, slice.contiguous, true, true);
                    }
                    answer = assembly_page(s.image, listing, limit, skip);
                    s.listings.remember(*r, std::move(listing));
                }
                out.functions[i] = std::move(answer);
            };
            const auto workers = std::min(
                {8u, std::max(1u, std::thread::hardware_concurrency()), static_cast<unsigned>((last - first + 15) / 16)});
            if (workers == 1 || (total < (64u << 10) && cached_rows < 512)) {
                for (auto i = first; i < last; ++i)
                    analyze(i);
            } else {
                std::atomic_size_t cursor{first};
                auto work = [&] {
                    DecoderScope decode;
                    for (;;) {
                        const auto i = cursor.fetch_add(4, std::memory_order_relaxed);
                        if (i >= last)
                            return;
                        for (auto j = i; j < std::min(i + 4, last); ++j)
                            analyze(j);
                    }
                };
                std::vector<std::future<void>> running;
                for (unsigned i = 1; i < workers; ++i) {
                    try {
                        running.push_back(std::async(std::launch::async, work));
                    } catch (const std::system_error &) {
                        break;
                    }
                }
                work();
                for (auto &job : running)
                    job.get();
            }
        };
        if (previous.valid())
            previous.get();
        if (device && last < functions.size())
            previous = std::async(std::launch::async | std::launch::deferred, std::move(format));
        else
            format();
        first = last;
    }
    if (previous.valid())
        previous.get();
    for (std::size_t i = 0; i < functions.size(); ++i) {
        if (source[i] != i) out.functions[i] = out.functions[source[i]];
        out.functions[i].requested_address = functions[i].address;
    }
    return out;
}
// The discovery budget limits one walk, not the sum of all decoded functions.
// Charge the actual listing and lazily allocated graphs, including guard pages
// and device buffers. The currently queried function always stays resident.
void FlowSession::State::trim() {
    constexpr std::size_t budget=128u<<20;
    std::size_t retained=0;
    // The rich history has eight entries. Charge even these smaller
    // copies to the shared budget, including cached guard pages.
    for (const auto &fn:projected) retained+=fn.storage_bytes();
    while (projected.size()>1 && (projected.size()>8 || retained>(2u<<20))) {
        retained-=projected.back().storage_bytes();
        projected.pop_back();
    }
    unsigned one_time=0;
    for (const auto &fn:functions) {
        retained+=fn.storage_bytes();
        one_time+=!fn.revisited;
    }
    while (functions.size()>1 && (retained>budget || functions.size()>evicted.size() || one_time>4)) {
        auto victim=std::prev(functions.end());
        if (one_time>unsigned(!functions.front().revisited)) {
            while (victim->revisited) --victim;
            --one_time;
        }
        retained-=victim->storage_bytes();
        evicted[next_evicted]=victim->range;
        next_evicted=(next_evicted+1)%evicted.size();
        for (auto &window:body_pages.recent)
            if (window.range==victim->range) window.index=SIZE_MAX;
        functions.erase(victim);
    }
}

FunctionView *FlowSession::State::find_function(FlowRange range) {
    const auto hit=std::find_if(functions.begin(),functions.end(),[&](const FunctionView &fn){return fn.range==range;});
    if (hit==functions.end()) return nullptr;
    if (hit!=functions.begin()) hit->revisited=true;
    functions.splice(functions.begin(),functions,hit);
    return &*hit;
}

FunctionView &FlowSession::State::function_for(FlowRange range) {
    if (auto *hit=find_function(range)) return *hit;
    const auto bytes = extent(image, range, 16u << 20);
    const bool contiguous = image.contiguous_code(range.start, bytes.size());
    auto *device = !bytes.empty() && contiguous ? gpu::Device::get(mode, false) : nullptr;
    std::vector<std::uint8_t> descriptors;
    if (device) {
        const auto part = bytes.first(std::min<std::size_t>(bytes.size(), 4u << 20));
        std::vector<std::uint8_t> input(part.begin(), part.end());
        hints(*device, input, descriptors);
    }
    constexpr std::size_t instruction_budget = 1u << 20;
    auto code = discover(image, range, bytes, descriptors, instruction_budget, contiguous);
    const auto cost=listing_bytes(code);
    const bool returning=std::find(evicted.begin(),evicted.end(),range)!=evicted.end();
    auto &fn=functions.emplace_front(range,std::move(code),cost,returning);
    trim();
    return fn;
}

FunctionView &FlowSession::State::view_for(FlowRange range,const FunctionCode *recent,Projection view) {
    const bool graph=view==Projection::Predecessors;
    if (!recent || (graph && mode==GpuMode::On)) return function_for(range);
    if (auto *hit=find_function(range)) return *hit;
    const auto hit=std::find_if(projected.begin(),projected.end(),[&](const auto &fn){return fn.range==range;});
    if (hit!=projected.end()) {
        if (graph && hit->code.labels.empty()) return function_for(range);
        projected.splice(projected.begin(),projected,hit);
        return projected.front();
    }
    const auto &src=*recent;
    if (!range.end || src.bound!=range.end || src.inferred || src.windowed || src.fragment ||
        src.overlap || (!src.partial.empty() && !src.switch_limited) || src.resume_rva ||
        src.ops.empty() || src.ops.size()>4096 ||
        !src.ops.contains(range.start) ||
        !image.contiguous_code(range.start,*range.end-range.start))
        return function_for(range);
    // Only display may include remote pieces or a partial selector
    // domain. Layout can count a wraparound edge in a split body.
    // Emit labels, including the entry, only for complete local graphs.
    const bool complete=src.partial.empty() && src.ops.begin()->first==range.start &&
        std::uint64_t(src.ops.rbegin()->first)+src.ops.rbegin()->second.ins.length<=*range.end;
    if (graph && !complete) return function_for(range);
    Code code;
    code.partial=src.partial;
    code.conditional_jump=src.conditional_jump;
    code.ops.reserve(src.ops.size());
    for (const auto &[ip,op]:src.ops) {
        if (op.ins.meta.category==ZYDIS_CATEGORY_INTERRUPT) return function_for(range);
        code.ops.push_back(op.as_flow(ip,image.pe.subsystem));
        // Incoming counts include calls into reachable code, even
        // indirect ones. Split the block without adding a caller edge.
        if (complete && (ip==range.start || op.incoming || op.non_branch_entry)) code.labels.push_back(ip);
        // Direct CALL operands are already present in the listing.
        // Preserve a coincident indirect root, but never turn CALL +0
        // into a second function entry because a body was queried first.
        if (op.indirect_entry) code.call_entries.push_back(ip);
    }
    // A later guard query needs the original slot order, including
    // aliases. Bound the copy by slots, not just distinct successors.
    std::size_t edges=0;
    for (const auto &[ip,targets]:src.jumps) edges+=targets.size();
    for (const auto &[ip,table]:src.switches) edges+=table.targets.size();
    if (edges>65536) return function_for(range);
    code.jumps=src.jumps;
    code.transfers=src.transfers;
    code.switches=src.switches;
    const auto bytes=listing_bytes(code);
    auto &fn=projected.emplace_front(range,std::move(code),bytes,false);
    if (complete) {
        if (graph) function_cfg(image,src);
        fn.basis=src.cfg;
    }
    if (!graph) trim(); // control_flow charges the graph after construction.
    return fn;
}

NativeAnswer FlowSession::assembly(FlowRange range, unsigned limit, unsigned skip,const FunctionCode *recent) {
    if (range.end)
        if (auto saved=state->listings.find(range)) return saved->page(state->image,limit,skip);
    return assembly_page(state->image,state->view_for(range,recent).code,limit,skip);
}

const FlowListing &FlowSession::catalog_listing(FlowRange range) {
    return state->function_for(range).code;
}

const FlowListing *FlowSession::body_listing(FlowRange range,bool prepare) {
    for (const auto &fn : state->functions)
        if (fn.range==range) return &fn.code;
    if (!prepare) return nullptr;
    // Padding can make even a two-instruction leaf span megabytes. A short
    // straight-line exit needs neither a bitmap nor a device upload. This
    // probe chooses the work order only, never the reachable addresses.
    auto bytes=extent(state->image,range,128);
    auto ip=range.start;
    for (unsigned i=0;i<24;++i) {
        const auto op=decode(state->image,ip,bytes,-1);
        if (!op.length || op.flow==Flow::Stop) return nullptr;
        if (op.flow!=Flow::Next) break;
        ip+=op.length;
        bytes=bytes.subspan(op.length);
    }
    return &state->function_for(range).code;
}

namespace {
InstructionPosition instruction_position(const Image &image,FlowRange range,const Code &code,
                                         std::uint32_t address,std::uint32_t *interior_start=nullptr,
                                         InstructionNeighbors *nearby=nullptr) {
    if (interior_start && code.overlapping) return InstructionPosition::Unknown;
    if (code.overlapping) nearby=nullptr;
    const auto &ops=code.ops;
    const auto absent=code.partial.empty() ? InstructionPosition::Unreached : InstructionPosition::Unknown;
    const auto it=std::upper_bound(ops.begin(),ops.end(),address,[](auto ip,const auto &op){return ip<op.ip;});
    if (nearby && it!=ops.end()) nearby->observe(address,it->ip);
    if (it!=ops.begin()) {
        const auto &op=it[-1];
        if (nearby) nearby->observe(address,op.ip);
        const auto delta=address-op.ip;
        if (!delta) return InstructionPosition::Start;
        if (delta<op.length) {
            if (interior_start) *interior_start=op.ip;
            return InstructionPosition::Interior;
        }
        if (delta==op.length && !op.stops()) return InstructionPosition::Fallthrough;
    }
    // The saved continuation is a reachable edge. A near-tail lookup can
    // establish alignment from it without expanding the whole function.
    if (!code.resume || address<*code.resume || address-*code.resume>65536 ||
        (it!=ops.begin() && it[-1].ip>=*code.resume)) return absent;
    auto ip=*code.resume;
    const auto bytes=extent(image,range,16u<<20);
    FunctionRegions regions{image,{range.start,range.start+static_cast<std::uint32_t>(bytes.size())},range.end.has_value()};
    const auto span=regions.locate(ip);
    if (address>=span.second) return absent;
    auto tail=image.at(ip,true);
    tail=tail.first(std::min<std::size_t>(tail.size(),span.second-ip));
    const auto required=std::min(tail.size(),std::size_t(address-ip)+15);
    if (!image.contiguous_code(ip,required)) return absent;
    const auto next_known=it==ops.end() ? UINT32_MAX : it->ip;
    NoReturnCalls exit_calls(image);
    while (ip<=address && !tail.empty()) {
        if (ip==address) return InstructionPosition::Start;
        const auto op=decode(image,ip,tail,-1);
        if (!op.length || next_known-ip<op.length) break;
        if (nearby) nearby->observe(address,ip);
        if (address-ip<op.length) {
            if (interior_start) *interior_start=ip;
            return InstructionPosition::Interior;
        }
        if (op.stops() || op.interrupt || (op.flow==Flow::Call &&
            exit_calls.stops(ip,op.target==missing ? std::nullopt : std::optional{op.target}))) break;
        tail=tail.subspan(op.length);
        ip+=op.length;
    }
    return absent;
}
} // namespace

std::string InstructionNeighbors::note() const {
    if (previous==UINT32_MAX && next==UINT32_MAX) return {};
    std::string out="; decoded";
    if (previous!=UINT32_MAX) out+=" +0x"+hex_rva(previous);
    if (next!=UINT32_MAX) out+=(previous==UINT32_MAX ? " +0x" : ", +0x")+hex_rva(next);
    return out;
}

InstructionPosition FlowSession::position(FlowRange range,std::uint32_t address,std::uint32_t *interior_start,
                                          InstructionNeighbors *nearby) {
    return instruction_position(state->image,range,state->function_for(range).code,address,interior_start,nearby);
}

NativeAnswer FlowSession::calls(FlowRange range,unsigned limit,unsigned skip,const FunctionCode *recent,
                                bool direct_only,const ExceptionPaths *paths,bool terse) {
    auto &fn=state->view_for(range,recent);
    const auto &ops=fn.code.ops;
    NativeAnswer out;
    if (ops.empty()) {
        out.error="could not decode function entry";
        return out;
    }
    const auto primary_call_order=[&]() -> std::uint32_t {
        // Earlier split ELF and MinGW pieces come after the ordinary
        // entry. Order direct-call pages and grouped calls identically.
        if (!range.end || ops.front().ip>=range.start) return 0;
        const auto first=std::ranges::lower_bound(ops,range.start,{},&Op::ip);
        return first!=ops.end() && first->ip==range.start ? static_cast<std::uint32_t>(first-ops.begin()) : 0;
    };
    // A missing path in a PE function does not invalidate a decoded CALL.
    // The next query rechecks the physical site and its primary extent.
    if (range.end && *range.end>range.start && !fn.code.overlapping && !fn.code.resume &&
        (fn.code.partial.empty() || !state->image.symbols))
        out.direct_call_owner=(std::uint64_t(range.start)<<32)|*range.end;
    if (paths && !fn.unwind_sites && !fn.unwind_partial) {
        fn.unwind_sites=unwind_call_sites(state->image,fn.code,range,*paths,fn.unwind_partial);
        if (!fn.unwind_sites) fn.unwind_partial=true;
        else {
            fn.bytes+=fn.unwind_sites->capacity()*sizeof(Op);
            state->trim();
        }
    }
    const std::span<const Op> exceptional=fn.unwind_sites ? *fn.unwind_sites : std::span<const Op>{};
    out.scope=direct_only ? "reachable direct calls" : "reachable calls";
    if (!fn.code.partial.empty()) out.scope+="; partial: "+fn.code.partial;
    append_return_gap(out.scope,state->image,ops);
    if (fn.unwind_partial) out.scope+="; partial: EH walk";
    if (paths && paths->split_incomplete) out.scope+="; partial: nested EH";
    if (!exceptional.empty() && (!direct_only || std::ranges::any_of(exceptional,[](const auto &op) {
        return op.target!=missing;
    }))) out.scope+="; includes EH";
    else if (paths && !paths->paths.empty()) {
        // A pad can jump to a separate cold row or contain no additional
        // calls. Preserve the independently verified protected ranges.
        std::vector<std::pair<std::uint32_t,std::uint32_t>> ranges;
        for (const auto &path:paths->paths) {
            if (path.begin<path.end) ranges.emplace_back(path.begin,path.end);
            ranges.insert(ranges.end(),path.ranges.begin(),path.ranges.end());
        }
        std::sort(ranges.begin(),ranges.end());
        const auto count=std::unique(ranges.begin(),ranges.end())-ranges.begin();
        out.scope+="; EH "+std::to_string(count)+" ranges";
    }
    if (paths && paths->format.find("unverified")!=std::string::npos) out.scope+="; personality unverified";
    // A call site can be far from any export or unwind row. Keep the
    // containing walk with this row only, not in the global reader index.
    const auto context=!range.end && !fn.code.overlapping ? range.start : UINT32_MAX;
    if (direct_only) {
        // The decoded relative target says where this CALL goes in the
        // file, including to a thunk. Do not resolve that thunk or expand callbacks.
        auto append=[&](const Op &op,bool eh) {
            if (op.target==missing) return;
            if (skip) {--skip; return;}
            if (out.lines.size()==limit) {out.limited=true; return;}
            auto text="+0x"+hex_rva(op.target);
            if (eh) text+=" ; EH";
            out.lines.push_back({op.ip,std::move(text),context});
        };
        const auto page=[&](std::span<const Op> normal,std::span<const Op> pads) {
            auto pad=pads.begin();
            for (const auto &op:normal) {
                if (out.limited) break;
                if (op.flow!=Flow::Call || op.target==missing) continue;
                while (pad!=pads.end() && pad->ip<op.ip && !out.limited) append(*pad++,true);
                if (!out.limited) append(op,false);
            }
            while (pad!=pads.end() && !out.limited) append(*pad++,true);
        };
        const auto first=primary_call_order();
        const auto pad=first ? std::ranges::lower_bound(exceptional,range.start,{},&Op::ip)-exceptional.begin() : 0;
        page(std::span(ops).subspan(first),exceptional.subspan(pad));
        if (first && !out.limited) page(std::span(ops).first(first),exceptional.first(pad));
        return out;
    }
    // Prefer a normal representative even when a landing pad has a lower
    // address. Callback proofs can only use sites in the ordinary graph.
    const auto at=[&](std::uint32_t i) -> const Op & {
        return i<ops.size() ? ops[i] : exceptional[i-ops.size()];
    };
    if (!fn.calls) {
        TailEdges tails(state->image,range,fn.code);
        std::vector<FunctionView::CallGroup> groups;
        std::unordered_map<std::uint32_t,std::size_t> direct_groups;
        const auto add=[&](std::uint32_t i,bool eh) {
            const auto &op=at(i);
            if (op.target!=missing) {
                const auto [it,inserted]=direct_groups.try_emplace(op.target,groups.size());
                if (!inserted) {
                    auto &group=groups[it->second];
                    if (eh) ++group.exceptional;
                    else if (group.sites<=group.other_sites.size()) group.other_sites[group.sites-1]=op.ip;
                    // ELF may prove the final call only, even if it shares
                    // a PLT entry with earlier calls. Keep that site when
                    // grouping, including beyond the callback preview.
                    if (op.no_return) {
                        if (group.terminal==missing) group.terminal=op.ip;
                        else group.more_terminal=true;
                    }
                    group.no_return&=op.no_return;
                    ++group.sites;
                    return;
                }
            }
            // Two indirect sites with the same operand can call different functions.
            groups.push_back({.index=i,.sites=1,.terminal=op.no_return ? op.ip : missing,
                              .expanded=eh,.no_return=op.no_return,.exceptional=eh ? 1u : 0u});
        };
        for (std::uint32_t n=0,i=primary_call_order();n<ops.size();++n,++i) {
            if (i==ops.size()) i=0;
            if (ops[i].flow==Flow::Call) add(i,false);
            else if (ops[i].flow==Flow::Jump && !fn.code.overlapping) {
                const auto edge=tails.classify(ops[i]);
                fn.unknown_tail|=edge==TailEdge::Unverified;
                if (edge!=TailEdge::Direct) continue;
                // Keep a tail site distinct even if an earlier CALL has
                // the same destination. No callback/return-site inference.
                groups.push_back({.index=i,.sites=1,.expanded=true});
            }
        }
        const auto ordinary=direct_groups.size();
        for (std::uint32_t j=0;j<exceptional.size();++j) add(static_cast<std::uint32_t>(ops.size())+j,true);
        const auto cost=groups.capacity()*sizeof(FunctionView::CallGroup);
        fn.pending_calls=ordinary;
        fn.calls.emplace(std::move(groups));
        fn.bytes+=cost;
        state->trim();
    }
    if (fn.unknown_tail) out.scope+="; unresolved external jump (target ownership or stack state)";
    auto &groups=*fn.calls;
    const auto first=std::min<std::size_t>(skip,groups.size());
    const auto last=first+std::min<std::size_t>(limit,groups.size()-first);
    out.limited=last<groups.size();
    out.lines.reserve(last-first);
    std::vector<std::uint32_t> sites;
    for (auto i=first;i<last;++i) {
        auto &group=groups[i];
        const auto &op=at(group.index);
        if (op.target==missing || group.expanded) continue;
        group.expanded=true;
        --fn.pending_calls;
        sites.push_back(op.ip);
        for (unsigned j=1;j<group.preview();++j) sites.push_back(group.other_sites[j-1]);
    }
    if (!sites.empty()) {
        const auto before=fn.predecessors.storage_bytes();
        auto added=callback_page(state->image,range.start,fn.code,sites,fn.predecessors,fn.pending_calls!=0);
        if (!added.empty()) {
            for (const auto &[ip,note]:added)
                fn.bytes+=sizeof(CallbackNotes::value_type)+4*sizeof(void *)+note.capacity();
            fn.callbacks.merge(added);
            state->trim();
        } else if (fn.predecessors.storage_bytes()>before) state->trim();
    }
    const auto &callbacks=fn.callbacks;
    NoReturnCalls contracts(state->image);
    for (auto i=first;i<last;++i) {
        const auto &group=groups[i];
        const auto &op=at(group.index);
        std::string text,raw;
        if (op.target!=missing) {
            const auto &image=state->image;
            text=image.display_name(op.target,256);
            if (!image.legacy_text && !image.project && !image.go_code(op.target)) {
                auto full=text.empty() ? image.display_name(op.target,1024) : text;
                if (auto brief=short_symbol(full); !brief.empty() && brief!=full) {
                    raw=std::move(full);
                    text=std::move(brief);
                }
            }
            const bool unnamed=text.empty();
            // The raw ELF slot view intentionally declines long template
            // names. The bounded display parser can still identify them.
            const bool short_import=terse && (unnamed || image.symbols);
            auto name=import_thunk_name(image,op.target,short_import);
            const bool ordinary=image.is_elf() && unnamed && name.empty();
            const auto where=[&]{return "+0x"+hex_rva(op.target);};
            if (!name.empty()) {
                // COFF sometimes names the thunk after the imported symbol.
                // Keep the target RVA and module, not two long copies of it.
                const auto suffix=name.rfind('!');
                if (unnamed || (suffix!=name.npos && text.size()>12 && text==std::string_view(name).substr(suffix+1)))
                    text=where();
                if (terse && !short_import && name.size()>32) {
                    auto brief=import_thunk_name(image,op.target,true);
                    if (!brief.empty() && brief.size()<name.size()) name=std::move(brief);
                }
                text+=" -> "+name;
            } else if (unnamed) {
                text=where();
                if (terse) {
                    auto brief=image.symbols ? compact_cpp_symbol(image,image.display_name(op.target,1024),false)
                                            : image.public_callee(op.target);
                    if (!brief.empty()) text+=" -> "+brief;
                }
            } else if (terse && text.size()>32 && !image.project && !image.go_code(op.target)) {
                auto brief=compact_cpp_symbol(image,text,false);
                if (!brief.empty()) {
                    auto label=where()+" -> "+brief;
                    if (label.size()<text.size()) text=std::move(label);
                }
            }
            if (group.sites>1) text+=" x"+std::to_string(group.sites);
            if (group.exceptional && group.exceptional<group.sites)
                text+=" ("+std::to_string(group.exceptional)+" EH)";
            const auto ordinary_end=text.size();
            if (!callbacks.empty()) {
                const auto before=text.size();
                // Shared implementations often have the same cases at
                // several callers. Preserve each site for input selection.
                const std::array sites{op.ip,group.other_sites[0],group.other_sites[1]};
                unsigned listed=0;
                for (unsigned j=0;j<group.preview();++j) {
                    if (listed&(1u<<j)) continue;
                    const auto it=callbacks.find(sites[j]);
                    if (it==callbacks.end()) continue;
                    text+=" ; ";
                    if (group.sites>1) {
                        text+="at +0x"+hex_rva(sites[j]);
                        for (auto k=j+1;k<group.preview();++k) {
                            const auto other=callbacks.find(sites[k]);
                            if (other==callbacks.end() || other->second!=it->second) continue;
                            text+=", +0x"+hex_rva(sites[k]);
                            listed|=1u<<k;
                        }
                        text+=" ";
                    }
                    text+=it->second;
                }
                if (text.size()!=before && group.sites-group.exceptional>group.preview()) text+=" ; ...";
            }
            // Keep the representative row anchored at its original CALL.
            // An ordinary repeated direct call can expose the already saved
            // other sites without replaying or changing any transfer proof.
            if (ordinary && group.preview()>=2 && text.size()==ordinary_end && range.end &&
                !fn.code.overlapping && fn.code.partial.empty() &&
                group.terminal==missing && (op.target<range.start || op.target>=*range.end)) {
                // display_name also rejects conflicting aliases and invalid
                // spellings. Only an explicit, non-truncated anonymous lookup
                // rules out an existing symbolic identity at this target.
                auto *table=state->image.symbols.get();
                const auto raw=table && !state->image.at(op.target,true).empty()
                    ? table->load(state->image).evidence_name(op.target)
                    : std::nullopt;
                const bool anonymous=raw && raw->empty() && !table->limited();
                const auto e8=[&](auto site) {
                    if (site<range.start || site>=*range.end || *range.end-site<5) return false;
                    const auto bytes=state->image.at(site,true);
                    return bytes.size()>=5 && bytes[0]==0xe8 &&
                        std::int64_t(site)+5+xref::detail::signed32(bytes.data()+1)==op.target;
                };
                const auto end=group.other_sites.begin()+group.preview()-1;
                if (anonymous && e8(op.ip) && std::all_of(group.other_sites.begin(),end,e8)) {
                    text+=" ; also at ";
                    for (auto site=group.other_sites.begin();site!=end;++site) {
                        if (site!=group.other_sites.begin()) text+=", ";
                        text+="+0x"+hex_rva(*site);
                    }
                    if (group.sites-group.exceptional>group.preview()) text+=", ...";
                }
            }
        } else {
            text=format_flow_instruction(state->image,op.ip,op.length,{});
            append_transfer(fn.code.transfers,op.ip,text);
        }
        if (op.flow==Flow::Jump) {
            text="tail "+text;
            if (text.find("+0x")==text.npos) text+=" (+0x"+hex_rva(op.target)+")";
        }
        if (group.exceptional==group.sites) text+=" ; EH";
        if (op.flow==Flow::Call && contracts.returns_twice(op.ip,op.target==missing ? std::nullopt : std::optional{op.target}))
            text+=" ; returns twice";
        if (group.no_return) text+=" ; noreturn";
        else if (group.terminal!=missing) {
            text+=" ; at +0x"+hex_rva(group.terminal)+" noreturn";
            if (group.more_terminal) text+=" ; ...";
        }
        out.lines.push_back({op.ip,std::move(text),context});
        out.lines.back().raw_name=std::move(raw);
    }
    return out;
}
namespace {
bool reached(const Code &code,std::uint32_t ip) {
    const auto it=std::lower_bound(code.ops.begin(),code.ops.end(),ip,[](const Op &op,auto at){return op.ip<at;});
    return it!=code.ops.end() && it->ip==ip;
}

const SwitchTable *switch_by_address(const std::map<std::uint32_t,SwitchTable> &tables,std::uint32_t at) {
    if (const auto direct=tables.find(at);direct!=tables.end()) return &direct->second;
    const SwitchTable *found=nullptr;
    for (auto it=tables.lower_bound(at);it!=tables.end() && it->first-at<=switch_entry_window;++it) {
        // The body prints the selector address. The outline can instead
        // point at an earlier table setup. Accept either if it is unique.
        if (it->second.proof_start!=at && it->second.compare!=at) continue;
        if (found) return nullptr;
        found=&it->second;
    }
    return found;
}

}

std::vector<NativeLine> switch_outline(const std::map<std::uint32_t,SwitchTable> &tables,bool wide_only,
                                       const std::function<bool(std::uint32_t)> &reached,FlowRange primary) {
    std::vector<NativeLine> rows;
    using Table=std::map<std::uint32_t,SwitchTable>::value_type;
    std::array<const Table *,2> largest{};
    auto rank=[&](const Table &t) {
        const auto main=primary.end && t.first>=primary.start && t.first<*primary.end;
        return std::pair{main,t.second.targets.size()};
    };
    for (const auto &item:tables) {
        if (item.second.targets.size()<4 || (wide_only && item.second.case_pages.size()<default_native_limit)) continue;
        if (!largest[0] || rank(item)>rank(*largest[0])) {
            largest[1]=largest[0]; largest[0]=&item;
        } else if (!largest[1] || rank(item)>rank(*largest[1])) largest[1]=&item;
    }
    for (auto item:largest) {
        if (!item) break;
        const auto &[jump,table]=*item;
        const auto last=table.targets.size()-1;
        const auto label=table.possible() ? "possible table " : "switch ";
        // The header has its own row even when another dispatch lands here.
        const auto start=switch_by_address(tables,table.proof_start)==&table ? table.proof_start : jump;
        rows.push_back({start,label+table.selector+"[0.."+std::to_string(last)+"] at +0x"+hex_rva(jump)});
        if (table.targets.size()>=32 && table.distinct_targets<=table.targets.size()/4)
            rows.back().text+=" ("+std::to_string(table.distinct_targets)+" targets)";
        if (item!=largest[0]) continue;
        const auto first_arm=rows.size();
        auto arm=[&](std::uint32_t ip,std::string name) {
            if (!reached(ip)) return;
            const auto same=std::find_if(rows.begin()+first_arm,rows.end(),[&](const auto &line){return line.rva==ip;});
            if (same!=rows.end()) same->text+=" / "+name;
            else rows.push_back({ip,std::move(name)});
        };
        auto show_case=[&](std::size_t i) {
            arm(table.targets[i],std::string(table.possible() ? "table[" : "case ")+std::to_string(i)+
                   (table.possible() ? "]" : ""));
        };
        for (auto i:std::array<std::size_t,3>{0,last/2,last}) show_case(i);
        for (const auto &dest:table.aliases) {
            if (rows.size()-first_arm>=3) break;
            if (std::none_of(rows.begin()+first_arm,rows.end(),[&](const auto &row){return row.rva==dest.ip;}))
                show_case(dest.last_case);
        }
        if (table.otherwise) arm(*table.otherwise,"default at guard +0x"+hex_rva(table.compare));
    }
    return rows;
}

namespace {
// Select a few real destinations from the discovered listing. Ranking edges
// never establishes a loop or a branch condition; the source instruction is
// retained so that either fact can be checked independently.
std::vector<NativeLine> function_outline(const Image &image,const Code &code,FlowRange range) {
    if (code.ops.size()<=4096 || (code.labels.size()<2 && code.switches.empty())) return {};
    const auto split=image.is_elf() && range.end &&
        (code.ops.front().ip<range.start || code.ops.back().ip>=*range.end);
    auto rows=switch_outline(code.switches,false,[&](auto ip){return reached(code,ip);},split ? range : FlowRange{});
    constexpr unsigned max_rows=8;
    auto append=[&](std::uint32_t ip,std::string text) {
        if (rows.size()<max_rows && reached(code,ip) &&
            std::none_of(rows.begin(),rows.end(),[&](const auto &line){return line.rva==ip;}))
            rows.push_back({ip,std::move(text)});
    };
    // Sparse state machines may have many proven branches even though
    // there is no dense switch. Put their actual dispatch on the first
    // page and sample only entries reached by this function walk.
    if (!code.jumps.empty() && rows.size()<max_rows) {
        const auto best=std::max_element(code.jumps.begin(),code.jumps.end(),
            [](const auto &a,const auto &b){return a.second.size()<b.second.size();});
        const auto &[site,targets]=*best;
        if (targets.size()>=4) {
            append(site,"dispatch +0x"+hex_rva(site)+", "+std::to_string(targets.size())+" known targets");
            const auto found=code.conditional_tables.find(site);
            if (found!=code.conditional_tables.end() && !found->second.selected.empty()) {
                const auto &known=found->second.selected;
                for (auto i:std::array<std::size_t,3>{0,known.size()/2,known.size()-1}) {
                    const auto [index,target]=known[i];
                    if ((i && known[i-1].first==index) || (i+1<known.size() && known[i+1].first==index)) continue;
                    append(target,"+0x"+hex_rva(site)+"["+std::to_string(index)+"]");
                }
            }
        }
    }
    const bool has_switch=!rows.empty();
    struct Edge { const Op *op=nullptr; std::uint32_t distance=0; };
    std::array<const Op *,3> entry{};
    std::array<Edge,3> forward{};
    Edge backward;
    unsigned heads=0;
    // A cold fragment can be millions of bytes away. The size of the
    // address gap must not outrank branches within the primary body.
    const auto main=[&](auto ip){return ip>=range.start && ip<*range.end;};
    std::size_t first=0;
    if (split) first=std::lower_bound(code.ops.begin(),code.ops.end(),range.start,
        [](const auto &op,auto at){return op.ip<at;})-code.ops.begin();
    for (std::size_t i=0;i<code.ops.size();++i) {
        const auto &op=code.ops[i];
        if (op.target==missing || op.target==op.ip+op.length) continue;
        if (split && (!main(op.ip) || !main(op.target))) continue;
        const bool conditional=op.flow==Flow::Conditional;
        if (!conditional && op.flow!=Flow::Jump) continue;
        if (op.target<=op.ip) {
            const auto distance=op.ip-op.target;
            if (distance>backward.distance) backward={&op,distance};
        } else if (conditional) {
            if (i-first<48 && heads<entry.size()) entry[heads++]=&op;
            const auto distance=op.target-op.ip;
            auto &candidate=forward[(i-first)*forward.size()/(code.ops.size()-first)];
            if (distance>candidate.distance) candidate={&op,distance};
        }
    }
    constexpr auto long_edge=256u;
    if (rows.empty() && backward.distance<long_edge &&
        std::none_of(forward.begin(),forward.end(),[&](const Edge &edge){return edge.distance>=long_edge;}))
        return local_outline(image,code,switch_by_address);
    auto add_edge=[&](const Op *op) {
        if (!op || rows.size()==max_rows) return;
        ZydisDecodedInstruction ins;
        if (!intel_decoder().read(image.at(op->ip,true),ins,nullptr)) return;
        std::string text=op->target<=op->ip ? "back edge from +0x" : "taken from +0x";
        text+=hex_rva(op->ip)+" (";
        if (op->flow==Flow::Conditional && op!=code.ops.data() && op[-1].ip+op[-1].length==op->ip &&
            !std::binary_search(code.labels.begin(),code.labels.end(),op->ip)) {
            ZydisDecodedInstruction prev;
            if (intel_decoder().read(image.at(op[-1].ip,true),prev,nullptr) &&
                (prev.mnemonic==ZYDIS_MNEMONIC_CMP || prev.mnemonic==ZYDIS_MNEMONIC_TEST))
                text+=format_flow_instruction(image,op[-1].ip,op[-1].length,{})+" / ";
        }
        text+=ZydisMnemonicGetString(ins.mnemonic);
        append(op->target,text+")");
    };
    if (!has_switch) for (auto op:entry) add_edge(op);
    if (backward.distance>=long_edge) add_edge(backward.op);
    for (const auto &edge:forward) if (edge.distance>=long_edge) add_edge(edge.op);
    if (!rows.empty() && rows.size()<max_rows)
        return local_outline(image,code,switch_by_address,std::move(rows));
    return rows;
}
}

// Explore a conditional arm only when a reader asks for a case whose
// selector is still unknown. Keep this temporary graph out of the function's
// verified listing, even when it rejoins a verified block before the load.
static void conditional_transitions(const Image &image,xref::FilePointers &pointers,
                                    ConditionalTable &slots,std::span<const Op> known) {
    const auto load=slots.loop_load;
    slots.loop_load=0; // one bounded search per cached table
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    if (!intel_decoder().read(image.at(load,true),ins,args) || ins.mnemonic!=ZYDIS_MNEMONIC_MOVSXD ||
        args[1].type!=ZYDIS_OPERAND_TYPE_MEMORY) return;
    const auto &mem=args[1].mem;
    std::uint64_t confirmed=0;
    for (const auto &[index,target]:slots.selected)
        if (index<64) confirmed|=UINT64_C(1)<<index;
    auto pending=slots.abi_indices&~confirmed;
    auto seen=confirmed|pending;
    unsigned fuel=1024;
    std::vector<Op> arm;
    std::vector<std::uint32_t> todo;
    auto locate=[](auto &ops,std::uint32_t ip) {
        return std::lower_bound(ops.begin(),ops.end(),ip,[](const Op &op,auto at){return op.ip<at;});
    };
    auto overlaps=[](auto &ops,auto it,const Op &op) {
        return (it!=ops.begin() && op.ip-it[-1].ip<it[-1].length) ||
               (it!=ops.end() && (it->ip==op.ip ? it->length!=op.length : it->ip-op.ip<op.length));
    };
    while (pending && fuel) {
        const auto from=std::countr_zero(pending);
        pending&=pending-1;
        const auto entry=xref::conditional_target(image,pointers,slots.function,slots.base,known,from);
        if (!entry || *entry==load) continue;
        arm.clear();
        todo.assign(1,*entry);
        bool returns=false;
        for (std::size_t cursor=0;cursor<todo.size() && fuel && arm.size()<192;++cursor) {
            const auto ip=todo[cursor];
            if (ip==load) {returns=true;continue;}
            if (ip<slots.function.first || ip>=slots.function.second) continue;
            const auto it=locate(arm,ip);
            if (it!=arm.end() && it->ip==ip) continue;
            --fuel;
            const auto op=decode(image,ip,image.at(ip,true),-1);
            if (!op.length || op.length>slots.function.second-ip || op.interrupt || op.flow==Flow::Call ||
                op.flow==Flow::IndirectJump || op.flow==Flow::Stop || overlaps(arm,it,op) ||
                overlaps(known,locate(known,ip),op)) continue;
            arm.insert(it,op);
            if (!op.stops()) todo.push_back(ip+op.length);
            if (op.target!=UINT32_MAX) todo.push_back(op.target);
        }
        if (!returns) continue;
        const auto next=conditional_successor_rows(image,arm,*entry,load,slots.base,mem.base,mem.index);
        for (auto rows=next&~seen;rows;rows&=rows-1) {
            const auto to=std::countr_zero(rows);
            if ((unsigned(to)>=slots.preview.count && slots.preview.count<xref::relative_preview) ||
                !xref::conditional_target(image,pointers,slots.function,slots.base,known,to)) continue;
            slots.transitions.emplace_back(static_cast<std::uint8_t>(to),static_cast<std::uint8_t>(from));
            seen|=UINT64_C(1)<<to;
            pending|=UINT64_C(1)<<to;
        }
    }
}

DispatchMappings FlowSession::dispatch_mappings(FlowRange range,std::uint32_t at) {
    const auto &tables=state->function_for(range).code.conditional_tables;
    const auto it=tables.find(at);
    return it!=tables.end() ? it->second.preview.mappings : DispatchMappings{};
}

const ResumeSummary *FlowSession::entry_states(FlowRange range) {
    if (!state->state_range || *state->state_range!=range) {
        state->summary=summarize_resume(state->image,*this,range,state->children);
        state->state_range=range;
    }
    return state->summary ? &*state->summary : nullptr;
}

CallCases FlowSession::call_cases(FlowRange range,std::uint32_t at,std::optional<std::uint64_t> input) {
    const auto &code=state->function_for(range).code;
    const auto it=std::lower_bound(code.ops.begin(),code.ops.end(),at,[](auto &op,auto key){return op.ip<key;});
    if (it==code.ops.end() || it->ip!=at || it->flow!=Flow::Call || it->target==missing) return {};
    CallCases cases;
    cases.requested=input;
    callback_notes(state->image,range.start,code,std::span(&at,1),&cases);
    if (cases.rows.empty()) return {};
    // The pointer walk already checked each forwarded target for executable
    // bytes. A callback belongs to its own function, not the wrapper's CFG.
    if (cases.callback) return cases;
    // Validate against the callee's own instruction boundaries. Loading a
    // different view may evict the caller, so do not use code past here.
    const auto home=state->image.function_home(cases.jump);
    if (!home) return {};
    const auto &callee=state->function_for({home->first,home->second}).code;
    const auto fn=state->image.function_range(cases.jump);
    if (!fn || callee.overlapping || !reached(callee,cases.jump)) return {};
    // A guarded input may select an entry after a reserved or invalid
    // row. Requiring a contiguous preview from index zero loses it.
    std::erase_if(cases.rows,[&](const auto &row){
        if (xref::valid_arm(state->image,*fn,callee.ops,row.target)) return false;
        cases.partial=true;
        return true;
    });
    return cases;
}

// Follow an explicit [*] or [index] request through the same entry proof
// as a focused query. Keep the resulting preview in the auxiliary listing.
// It must neither identify primary edges nor depend on a previous request.
FlowListing &FlowSession::case_listing(FlowRange range,std::uint32_t at,std::string *via) {
    auto &primary=state->function_for(range).code;
    if (!range.end || primary.conditional_tables.empty() || reached(primary,at)) return primary;
    auto proof=conditional_local(range,at,std::nullopt,{},0,0,false);
    if (!proof || !state->table_view || !state->handlers || state->handlers->range!=range) return primary;
    auto &listing=state->handlers->code;
    const auto &ops=listing.ops;
    const auto site=std::lower_bound(ops.begin(),ops.end(),at,[](const Op &op,auto ip){return op.ip<ip;});
    if (site==ops.end() || site->ip!=at || site->flow!=Flow::IndirectJump) return primary;
    if (!listing.conditional_tables.contains(at)) {
        const FunctionRegions::Span span{range.start,*range.end};
        auto tables=relative_arm_tables(state->image,span,ops,state->handlers->graph->cfg->entries,std::span(&at,1));
        if (tables.empty()) return primary;
        auto &table=tables.front();
        listing.conditional_tables.emplace(at,ConditionalTable{table.base,std::move(table.preview),span,false,{}});
    }
    if (via) *via=std::move(proof->scope);
    return listing;
}

// Enumerate raw indices on request. Keep the ordinary view compact and
// never turn a conditional table prefix into verified successors.
std::optional<NativeAnswer> FlowSession::table_cases(FlowRange range,std::uint32_t at,unsigned limit,unsigned skip) {
    std::string via;
    const auto &code=case_listing(range,at,&via);
    const auto *table=switch_by_address(code.switches,at);
    const auto conditional=code.conditional_tables.find(at);
    const auto *slots=conditional==code.conditional_tables.end() ? nullptr : &conditional->second;
    const auto bytes=code.byte_tables.find(at);
    NativeAnswer out;
    std::size_t count;
    if (table) {
        count=table->targets.size();
        out.scope=table->prefix ? "known slots, selector range unproven" :
            table->possible() ? "possible switch, other paths unresolved" : "switch";
    } else if (slots && slots->preview.count) {
        count=slots->preview.count;
        out.scope=via.empty() ? "conditional table, selector range unproven" : "conditional table";
        if (count==xref::relative_preview) out.scope+="; preview";
        if (slots->conditional_base) out.scope+="; assumes table base +0x"+hex_rva(slots->base);
    } else if (bytes!=code.byte_tables.end()) {
        count=256;
        out.scope=bytes->second.abi ? "byte dispatch (Win64 ABI)" : "byte dispatch";
    } else if (slots && !slots->selected.empty()) {
        count=slots->selected.size();
        out.scope=code.partial.empty() ? "known indices" : "known indices, other paths unresolved";
    } else return {};
    // A target address by itself reopens its enclosing function. Keep
    // the selector with the result so @N follows the same proof as [i],
    // even when the page starts mid-table or two slots share a target.
    out.state_origin=at;
    out.scope+="; "+std::to_string(count)+" slots";
    if (!via.empty()) out.scope+="; via "+via;
    const auto first=std::min<std::size_t>(count,skip);
    const auto end=first+std::min<std::size_t>(limit,count-first);
    out.limited=end<count;
    xref::FilePointers pointers(state->image);
    DispatchPreview alias;
    if (table && first<end) xref::case_input(state->image,range,code,*table,alias);
    const auto &input=!table && slots && slots->preview.count ? slots->preview : alias;
    for (auto i=first;i<end;++i) {
        auto index=static_cast<std::uint32_t>(i);
        std::optional<std::uint32_t> dest;
        std::string detail;
        if (table) dest=table->targets[i];
        else if (slots && slots->preview.count)
            dest=xref::conditional_target(state->image,pointers,slots->function,slots->base,code.ops,index);
        else if (bytes!=code.byte_tables.end()) dest=pointers.get(bytes->second.base+index*8);
        else if (slots) {
            index=slots->selected[i].first;
            dest=slots->selected[i].second;
        }
        if (input.input) detail=" ; "+std::string(input.input)+"=0x"+hex_rva(input.bias+i);
        if (input.remapped==static_cast<int>(index))
            detail+=" ; input remapped to index "+std::to_string(input.replacement);
        if (dest) out.lines.push_back({.rva=*dest,.text="["+std::to_string(index)+"]"+detail,
                                       .state_value=index});
    }
    return out;
}

std::optional<FlowSession::CaseTarget> FlowSession::case_target(FlowRange range,std::uint32_t at,
                                                                std::uint32_t index,std::string &error) {
    auto missing_case=[&](std::string reason) -> std::optional<CaseTarget> {
        error="case "+std::to_string(index)+" "+reason;
        return {};
    };
    auto outside=[&](std::size_t count,bool partial) {
        if (!count) return missing_case("not among recovered indices");
        return missing_case(std::string(partial ? "outside known slots 0.." : "outside 0..")+std::to_string(count-1));
    };
    auto &code=case_listing(range,at);
    const auto *table=switch_by_address(code.switches,at);
    if (!table) {
        const auto conditional=code.conditional_tables.find(at);
        if (conditional!=code.conditional_tables.end()) {
            auto &slots=conditional->second;
            const auto &known=slots.selected;
            const auto it=std::lower_bound(known.begin(),known.end(),index,
                                          [](auto choice,auto key){return choice.first<key;});
            if (it!=known.end() && it->first==index) {
                // The same index can select different tables on two paths.
                if (it+1!=known.end() && it[1].first==index)
                    return missing_case("has multiple targets (+0x"+hex_rva(it->second)+", +0x"+
                                        hex_rva(it[1].second)+(it+2!=known.end() && it[2].first==index ? ", ...)" : ")"));
                if (reached(code,it->second)) return CaseTarget{it->second,slots.preview.count!=0};
                if (range.end && (it->second<range.start || it->second>=*range.end)) {
                    const auto piece=state->image.runtime_piece(it->second);
                    if ((!piece || piece->entry!=range.start) && !state->image.at(it->second,true).empty())
                        return CaseTarget{it->second,slots.preview.count!=0,false,true};
                }
            }
            if (index>=slots.preview.count && slots.preview.count<xref::relative_preview) {
                if (it!=known.end() && it->first==index)
                    return missing_case("target +0x"+hex_rva(it->second)+" not decoded");
                return outside(slots.preview.count,true);
            }
            xref::FilePointers pointers(state->image);
            if (auto dest=xref::conditional_target(state->image,pointers,slots.function,slots.base,code.ops,index)) {
                const bool guarded=index<64 && (slots.guarded_indices&(UINT64_C(1)<<index));
                const bool abi=index<64 && (slots.abi_indices&(UINT64_C(1)<<index));
                int parent=-1;
                if (!abi && !guarded && index<64 && slots.abi_indices) {
                    if (slots.loop_load) conditional_transitions(state->image,pointers,slots,code.ops);
                    for (auto [to,from]:slots.transitions) if (index==to) {parent=from;break;}
                }
                return CaseTarget{*dest,false,true,false,slots.conditional_base ? slots.base : 0,guarded,abi,parent,
                                  slots.preview.remapped>=0 && index==unsigned(slots.preview.remapped)
                                      ? slots.preview.replacement : -1};
            }
            return missing_case("has no verified target");
        }
        const auto direct=code.byte_tables.find(at);
        if (direct==code.byte_tables.end()) {
            error="no switch table recovered at +0x"+hex_rva(at);
            return {};
        }
        if (index>=256) return outside(256,false);
        // Retain just the verified base, even for hundreds of dispatch sites
        // sharing a table. Re-read the requested slot on explicit selection.
        const auto target=xref::FilePointers(state->image).get(direct->second.base+index*8);
        if (!target || !reached(code,*target)) return missing_case("has no verified target");
        return CaseTarget{.ip=*target,.alternate_entry=false,.abi_table=direct->second.abi};
    }
    if (index>=table->targets.size()) return outside(table->targets.size(),table->prefix || table->possible());
    const auto target=table->targets[index];
    if (reached(code,target)) {
        CaseTarget arm{target,table->possible()};
        arm.closed_switch=range.end && !table->possible() && !table->prefix && !table->roots_only &&
            !code.overlapping && !code.resume && !code.apx && code.partial.empty() && reached(code,at);
        return arm;
    }
    if (range.end && (target<range.start || target>=*range.end)) {
        const auto piece=state->image.runtime_piece(target);
        // read_switch already validated the exact remote destination. A
        // shared cold label need not begin its own unwind record.
        if ((!piece || piece->entry!=range.start) && !state->image.at(target,true).empty())
            return CaseTarget{target,table->possible(),false,true};
    }
    return missing_case("target +0x"+hex_rva(target)+" not decoded");
}

bool FlowSession::switch_default(FlowRange range,std::uint32_t target) {
    const auto &code=state->function_for(range).code;
    for (const auto &[jump,table]:code.switches) {
        if (table.otherwise!=target) continue;
        auto it=std::lower_bound(code.ops.begin(),code.ops.end(),table.proof_start,
                                 [](const auto &op,auto ip){return op.ip<ip;});
        for (;it!=code.ops.end() && it->ip<jump;++it)
            if (it->flow==Flow::Conditional && it->target==target) return true;
    }
    return false;
}

NativeAnswer apx_assembly_page(const Image &image,FlowRange range,unsigned limit,unsigned skip,
                               BodyFormat format,const FlowListing *listing) {
    if (!listing) {
        // A fragment or inferred extent keeps the original 4096-op budget.
        const auto bytes=extent(image,range,65536);
        const auto local=discover(image,range,bytes,{},4096,image.contiguous_code(range.start,bytes.size()));
        return apx_assembly_page(image,range,limit,skip,format,&local);
    }
    auto first=skip;
    if (format.call_site!=missing) {
        const auto &ops=listing->ops;
        const auto at=std::ranges::lower_bound(ops,format.call_site,{},&Op::ip);
        if (at!=ops.end() && at->ip==format.call_site && !listing->overlapping && !listing->resume &&
            limit && (format.focus_source ||
                      listed_call(image,*at,format,range.end && listing->partial.empty() ? &listing->transfers : nullptr))) {
            if (!skip) first=static_cast<unsigned>(at-ops.begin())/limit*limit;
        } else if (format.require_call) return no_call_page();
    }
    auto result=assembly_page(image,*listing,limit,first);
    if (first!=skip) result.selected_page_skip=first;
    result.scope+="; x64 extensions";
    return result;
}

NativeAnswer FlowSession::body(FlowRange range, NativeMode mode, unsigned limit, unsigned skip,BodyFormat format,
                               const ExceptionPaths *paths) {
    auto &fn=state->function_for(range);
    const auto &code=fn.code;
    if (code.apx) return apx_assembly_page(state->image,range,limit,skip,format,&code);
    if (format.require_call && mode==NativeMode::Explain && paths && paths->gnu_roots &&
        !std::ranges::binary_search(code.ops,format.call_site,{},&FlowInstruction::ip)) {
        const bool fresh=!fn.cleanup_calls;
        auto result=large_cleanup_call(state->image,code,range,*paths,fn.cleanup_calls,format.call_site,limit,skip);
        if (fresh && fn.cleanup_calls && !fn.cleanup_calls->empty()) {
            fn.bytes+=fn.cleanup_calls->capacity()*sizeof(NativeLine);
            for (const auto &line:*fn.cleanup_calls) fn.bytes+=line.text.capacity();
            state->trim();
        }
        return result;
    }
    const bool show=format.overview && mode==NativeMode::Explain && !skip && limit>=default_native_limit;
    if (show && !fn.outline) fn.outline=function_outline(state->image,code,range);
    const unsigned count=show ? static_cast<unsigned>(fn.outline->size()) : 0;
    const bool focus=format.call_site!=UINT32_MAX && !code.overlapping && !code.resume &&
        (format.require_call || ((show || format.focus_source) &&
         (format.focus_source || !state->image.symbols || (code.partial.empty() && code.switches.empty())) &&
         range.end && !code.ops.empty() &&
         code.ops.front().ip>=range.start && code.ops.back().ip<*range.end));
    if (format.require_call && !focus) return no_call_page();
    // Verify a partially recovered switch graph once per function, not
    // separately for every call or for each of its rendering windows.
    const bool point=format.require_call && limit==1 && !skip && !count && !state->image.project;
    if (point && range.end && !fn.call_exits && !code.partial.empty() && !code.incoming.empty() &&
        !code.switches.empty() && code.incoming.size()==code.labels.size() && code.jumps.empty() &&
        code.call_entries.empty())
        fn.call_exits=switch_call_writes(state->image,code.switches,code.partial,range.start,*range.end);
    const auto before=fn.storage_bytes();
    auto result=state->body_pages.page(state->image,range,fn.offsets,{code,fn.predecessors},
                                       mode,limit-count,skip,
                                       {count!=0,format.terse,focus ? format.call_site : UINT32_MAX,
                                        format.direct_ref_target,format.require_call,format.source_map,focus && format.focus_source},count,
                                       point && fn.call_exits.value_or(false));
    if (count && result.error.empty() && !result.selected_page_skip) {
        result.lines.insert(result.lines.begin(),fn.outline->begin(),fn.outline->end());
        result.outline_rows=count;
    }
    result.resume_rva=code.resume;
    if (!format.require_call && result.error.empty()) append_conditional_jump(result.scope,code.conditional_jump);
    if (fn.storage_bytes()>before) state->trim();
    return result;
}

namespace {
// Numeric accumulators can repeat thousands of times in unrolled code. All
// iterations read the same registers and update the same lanes. Keep the last
// IP for backward tracing and report the exact original extent in the answer.
unsigned first_xmm_repeat(const Image &image,std::span<const Op> ops,unsigned first,unsigned last) {
    if (last-first<2) return last;
    const auto &end=ops[last];
    const unsigned length=end.length;
    if (!length || ops[last-1].length!=length || ops[last-2].length!=length ||
        end.ip-ops[last-2].ip!=2*length || end.ip-ops[last-1].ip!=length) return last;
    const auto start=ops[first].ip;
    const auto bytes=image.at(start,true);
    const auto extent=std::size_t(end.ip-start)+length;
    if (extent>bytes.size()) return last;
    const auto *pattern=bytes.data()+(end.ip-start);
    if (std::memcmp(pattern-length,pattern,length) || std::memcmp(pattern-2*length,pattern,length)) return last;
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand operands[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    if (!intel_decoder().read(bytes.subspan(end.ip-start,length),ins,operands) || !xmm_accumulates(ins,operands) ||
        !image.contiguous_code(start,extent)) return last;
    unsigned pos=last-2;
    while (pos>first && ops[pos-1].length==length && ops[pos].ip-ops[pos-1].ip==length &&
           !std::memcmp(bytes.data()+(ops[pos-1].ip-start),pattern,length)) --pos;
    return pos;
}
}

// An unresolved indirect edge or a resumable interrupt elsewhere can
// make a global reaching definition unsound. Follow only direct edges
// into the use. A stopped arm supplies no predecessor, even when the
// instruction immediately after the trap is in another decoded block.
static std::optional<NativeAnswer> incoming_path(const Image &image,const FlowAnalysis &g,FlowRange range,
        unsigned block,std::uint32_t target,std::string_view reg,unsigned limit,
        std::span<std::uint32_t> history,std::size_t begin) {
    if (!range.end || g.code.resume || g.code.overlapping || !g.code.call_entries.empty() ||
        (g.code.partial!="interrupt transfer" &&
         g.code.partial.find("unresolved indirect jump")==std::string::npos &&
         g.code.partial.find("table bounds proven on known paths only")==std::string::npos)) return {};
    const auto &ops=g.code.ops;
    unsigned edge=missing;
    bool entry=false;
    std::array<unsigned,32> seen{};
    for (unsigned steps=0;steps<seen.size() && begin;++steps) {
        if (g.cfg->call_entry(block,range.start)) return {};
        const auto incoming=g.cfg->predecessors(block);
        if (ops[g.cfg->blocks[block].first].ip==range.start) {
            entry=incoming.empty();
            break;
        }
        if (incoming.size()!=1) break;
        seen[steps]=block;
        const auto pred=incoming.front();
        const auto &p=g.cfg->blocks[pred];
        if (p.taken!=block && p.fall!=block) break;
        if (std::find(seen.begin(),seen.begin()+steps+1,pred)!=seen.begin()+steps+1) return {};
        if (edge==missing) edge=ops[p.last].ip;
        for (auto i=p.last+1;i>p.first && begin;) history[--begin]=ops[--i].ip;
        block=pred;
    }
    // The last definition can be different on the first visit and on a
    // loop back edge. Require a real writer on each direct predecessor.
    const auto joined=[&] {
        return joined_paths(g,image,block,range.start,target,reg,history.subspan(begin),false,limit,JoinKind::Direct);
    };
    if (edge==missing) return joined();
    auto scan=g.scan();
    scan.expand_returns=true;
    auto out=origin_query(image,range.start,target,reg,limit,history.subspan(begin),entry,&scan);
    if (!out.error.empty()) return {};
    if (out.lines.empty()) return joined();
    constexpr std::string_view common="known predecessor path";
    const auto via="via +0x"+hex_rva(edge);
    if (out.scope.starts_with(common)) out.scope.replace(0,common.size(),via);
    else out.scope=via+"; "+out.scope;
    return out;
}

static bool padded_flow_exit(const Image &image,FlowRange range,const FlowListing &code) {
    if (!range.end || image.sysv_abi() || code.overlapping || code.resume || code.switch_limited ||
        !code.call_entries.empty() || code.partial!="extent ends at fall-through" || code.ops.empty()) return false;
    const auto &last=code.ops.back();
    return padded_runtime_exit(image,range.start,*range.end,last.ip,last.length);
}

// GNU landing pads run in the protected function's frame. Only the
// stack history can cross this boundary. Use a prefix ending at each
// protected CALL; its normal successor may contain unrelated writes.
// Do not add any edges to the shared control-flow or register graphs.
static void prior_pad_writes(const FlowAnalysis &g,const Image &image,std::uint32_t entry,std::uint32_t ip,
        const OriginScan::StackRead &read,NativeAnswer &result,unsigned limit) {
    if (!result.error.empty() || result.limited || result.lines.size()>=limit ||
        result.scope.find("stack value unresolved")==result.scope.npos ||
        !g.code.partial.empty() || g.code.overlapping || g.code.resume || g.code.switch_limited ||
        !g.cfg->exceptions || !g.cfg->exceptions->precise_calls || image.go_code(entry)) return;
    const auto first=g.cfg->block_at(ip);
    if (first==missing) return;
    const auto &ops=g.code.ops;
    auto work=StackWork::for_origin(g);
    auto charge=[&](std::size_t cost) {
        if (cost>work.primary) return false;
        work.primary-=static_cast<unsigned>(cost);
        return true;
    };
    // Prefixes sharing a block start can have different exit points.
    // An exceptional and an ordinary exit at the same CALL differ too.
    struct Prefix { unsigned last; bool unwinds; };
    std::vector<Prefix> queue;
    std::unordered_map<unsigned,unsigned> ids;
    std::vector<StackBlock> blocks;
    auto index=[&](unsigned last,bool unwinds) {
        const auto [it,fresh]=ids.try_emplace(last*2+unwinds,static_cast<unsigned>(queue.size()));
        if (fresh) queue.push_back({last,unwinds});
        return it->second;
    };
    index(g.cfg->blocks[first].last,false);
    bool cycle=false;
    std::size_t cost=0;
    for (unsigned i=0;i<queue.size();++i) {
        const auto [last,unwinds]=queue[i];
        const auto block=g.cfg->owner[last];
        if (g.cfg->call_entry(block,entry)) return;
        const auto begin=g.cfg->blocks[block].first;
        const auto parents=g.cfg->predecessors(block);
        if (!charge(parents.size()+1)) return;
        auto &b=blocks.emplace_back();
        b.code=std::span(ops).subspan(begin,last-begin+1);
        b.unwinds=unwinds;
        if (i) cost+=b.code.size();
        if (cost>work.primary) return;
        for (auto p:parents) {
            const auto parent=index(g.cfg->blocks[p].last,false);
            cycle|=!parent;
            b.parents.push_back(parent);
        }
        if (!g.cfg->external(block)) continue;
        const auto actions=g.cfg->exceptions->to(b.code.front().ip);
        if (!charge(actions.size()+1)) return;
        auto protected_calls=[&](std::uint32_t lo,std::uint32_t hi) {
            if (lo>=hi || !charge(1)) return false;
            auto op=std::lower_bound(ops.begin(),ops.end(),lo,[](const auto &x,auto at){return x.ip<at;});
            bool found=false;
            while (lo<hi) {
                if (!charge(1) || op==ops.end() || op->ip!=lo || !op->length || op->length>hi-lo) return false;
                lo+=op->length;
                if (op->flow==Flow::Call && op->target!=lo) {
                    b.parents.push_back(index(static_cast<unsigned>(op-ops.begin()),true));
                    found=true;
                }
                ++op;
            }
            return found;
        };
        const auto normal=b.parents.size();
        for (const auto &edge:actions) {
            // A continuation or an undeclared protected interval is
            // another possible input with no proven call-site origin.
            if (edge.begin>=edge.end || !protected_calls(edge.begin,edge.end)) return;
        }
        if (normal==b.parents.size()) return;
        std::ranges::sort(b.parents);
        b.parents.erase(std::unique(b.parents.begin(),b.parents.end()),b.parents.end());
    }
    auto &code=blocks[0].code;
    const auto load=static_cast<unsigned>(std::lower_bound(code.begin(),code.end(),ip,
        [](const Op &op,auto at){return op.ip<at;})-code.begin());
    if (load>=code.size() || code[load].ip!=ip) return;
    if (!cycle) code=code.first(load+1);
    auto earlier=earlier_stack_writes(image,entry,blocks,load,read,work.primary,g.origin);
    if (!earlier) return;
    const auto calls=earlier->calls.size();
    result.scope+="; earlier writes only, ";
    if (calls==1) result.scope+="call +0x"+hex_rva(earlier->calls[0])+" may write";
    else result.scope+=std::to_string(calls)+" calls may write";
    if (!earlier->aliases.empty()) result.scope+=", possible alias";
    std::vector<NativeLine> inputs;
    OriginAssumptions assumptions;
    auto append=[&](NativeLine &line) {
        if (result.lines.size()<limit) result.lines.push_back(std::move(line));
        else result.limited=true;
    };
    for (auto &store:earlier->stores) {
        if (result.lines.size()>=limit) { result.limited=true; break; }
        store_input(g,image,entry,store,work,assumptions,inputs,StoreUse::BlockOnly);
        constexpr std::string_view tag="stack store: ";
        if (store.line.text.starts_with(tag)) store.line.text.erase(0,tag.size());
        store.line.text.insert(0,"earlier: ");
        append(store.line);
    }
    for (auto &line:inputs) append(line);
    for (auto &line:earlier->aliases) append(line);
    assumptions.note(result,image);
}

static NativeAnswer local_evidence(const Image &image,FlowAnalysis &g,FlowRange range,std::uint32_t target,
                                   NativeMode mode,std::string_view reg,unsigned limit,bool function_entry,bool terse,
                                   bool unwind=true) {
    auto block=g.cfg->block_at(target);
    if (block==missing) {
        NativeAnswer out;
        InstructionNeighbors nearby;
        if (instruction_position(image,range,g.code,target,nullptr,&nearby)==InstructionPosition::Interior) {
            out.error="address inside a decoded instruction"+nearby.note();
            return out;
        }
        out.scope="target not reached at an instruction boundary"+nearby.note();
        if (!g.code.partial.empty()) out.scope+="; partial: "+g.code.partial;
        return out;
    }
    const auto &ops=g.code.ops;
    const auto &b=g.cfg->blocks[block];
    auto pos=static_cast<unsigned>(std::lower_bound(ops.begin()+b.first,ops.begin()+b.last+1,target,
        [](const Op &op,std::uint32_t ip){return op.ip<ip;})-ops.begin());
    // A branch, switch/transfer target or discovered internal call entry
    // starts a new block. Do not append a CALL from a predecessor block
    // to the conditional-return evidence here.
    const bool same_block_call=pos>b.first && ops[pos-1].flow==Flow::Call &&
        std::uint64_t(ops[pos-1].ip)+ops[pos-1].length==target;
    const auto annotate=[&](NativeAnswer &result) {
        if (!g.code.partial.empty()) result.scope+="; partial: "+g.code.partial;
        if (!range.end && !g.code.overlapping)
            for (auto &line:result.lines)
                if (line.reader_entry==UINT32_MAX && reached(g.code,line.rva)) line.reader_entry=range.start;
    };
    if (mode==NativeMode::Branch) {
        auto result=branch_writers(g,image,block,pos,range.start,limit,nullptr,nullptr,terse);
        annotate(result);
        return result;
    }
    const bool vector=reg.starts_with("xmm");
    // A padded end after a separate arm must not hide earlier incoming
    // definitions. Require the same runtime-boundary proof as call inputs.
    // Keep the partial scope: the final instruction may still fall through.
    const auto known_gap=[&] {
        if (!function_entry) return false;
        if (!g.padded_exit) g.padded_exit=padded_flow_exit(image,range,g.code);
        return *g.padded_exit;
    };
    // The handler graph admits a remaining indirect exit only when
    // every known entry and edge was visited. Keep the direct evidence
    // under the explicit partial scope rather than picking a single pad.
    const bool walk=g.code.partial.empty() || !g.cfg->entries.empty() || known_gap();
    OriginHistory prefix(g,image,range.start,pos,origin_join_work(*g.cfg),walk,vector);
    block=prefix.block;
    const auto reached=prefix.reached,join=prefix.join;
    const auto &repeats=prefix.repeats;
    if (mode==NativeMode::Origin && reg.starts_with("mem")) {
        auto result=stack_evidence(g,image,range.start,target,prefix.path(),
                                   reg,limit,function_entry,walk);
        if (unwind && result.lines.empty())
            if (const auto read=stack_operand(reg))
                prior_pad_writes(g,image,range.start,target,*read,result,limit);
        annotate(result);
        return result;
    }
    auto source=g.scan();
    StackOrigin fields;
    if (mode==NativeMode::Origin && !vector && !g.code.overlapping && !g.code.resume) {
        source.show_candidates=function_entry && g.code.partial.empty() && !g.code.switch_limited && !image.sysv_abi() &&
            !g.cfg->has_extra_entry(range.start) && !image.go_code(range.start);
        source.stack_fields=&fields;
        if (function_entry && reached && !join && repeats.empty() && g.code.partial.empty() &&
            !g.cfg->has_extra_entry(range.start) && g.cfg->blocks.size()==1 && !g.code.switch_limited &&
            target==ops.back().ip && ops.front().ip==range.start) source.complete_return=g.cfg;
        // Convert at the source instruction. The handoff traces only
        // its prefix, so later writes at the integer use cannot flow
        // backwards into the FP or bit-copy operand.
        source.follow_xmm=function_entry && (!image.sysv_abi() || image.is_elf()) &&
            !image.go_code(range.start);
    }
    OriginInputs inputs(g,image,range.start);
    if (mode==NativeMode::Origin && function_entry && join && walk && g.cfg->entries.empty() &&
        !g.code.overlapping && !g.code.resume && !image.go_code(range.start)) {
        if (vector) source.joined=&inputs;
        else if (source.follow_xmm) source.query_inputs=&inputs;
    }
    source.report_vector_stack_slice=mode==NativeMode::Origin && !join && reached && function_entry &&
        g.code.partial.empty() && !g.code.overlapping && !g.code.resume;
    source.expand_returns=true;
    source.report_partial_returns=mode==NativeMode::Origin && same_block_call &&
        image.is_elf() && image.sysv_abi() &&
        g.code.partial.empty() && !g.code.overlapping && !g.code.resume;
    auto result=origin_query(image,range.start,target,reg,limit,
                            prefix.path(),function_entry && reached,&source);
    if (!fields.stores.empty()) {
        result.scope+="; stack read parts";
        append_stack_fields(g,image,range.start,fields,result,limit,function_entry,walk);
        source.qualify(result);
        annotate(result);
        return result;
    }
    if (!walk && function_entry && result.error.empty() && result.lines.empty() && !reached && prefix.begin) {
        if (auto path=incoming_path(image,g,range,block,target,reg,limit,prefix.history,prefix.begin)) {
            annotate(*path);
            return std::move(*path);
        }
    }
    if (join && walk && source.candidate_from==UINT32_MAX &&
        (source.needs_stack_path || source.needs_operand_paths || !source.xmm_pending.empty())) {
        if (auto paths=joined_paths(g,image,block,range.start,target,reg,prefix.path(),
                                    function_entry,limit,source.needs_stack_path ? JoinKind::Stack : JoinKind::Operands,
                                    source.follow_xmm)) {
            result=std::move(*paths);
            source.pending={};
            source.xmm_pending.clear();
            source.stack_read.reset();
        }
    }
    if (!source.xmm_pending.empty()) {
        if (join && walk)
            xmm_predecessors(g,image,block,range.start,source.xmm_pending,function_entry,result,source);
        else if (prefix.exhausted) result.scope+="; partial: local history budget";
    }
    if (prefix.exhausted && !source.pending.empty() && source.xmm_pending.empty())
        result.scope+="; partial: local history budget";
    if (vector) {
        constexpr std::string_view path="; known predecessor path";
        if (result.scope.find("; reaching definitions at control-flow join")!=result.scope.npos)
            if (auto p=result.scope.find(path);p!=result.scope.npos) result.scope.erase(p,path.size());
    }
    std::vector<DeferredLoad> loads;
    if (join && source.stack_read) loads.emplace_back().read=*source.stack_read;
    bool missing_base=false;
    if (join && walk && !source.pending.empty()) {
        auto extra=join_origin(g,image,block,range.start,pos,function_entry,source,
                               loads,static_cast<unsigned>(result.lines.size()));
        // A complete frame proof supplies the base even if a separate
        // register search did not reach the prologue.
        missing_base=source.pending_base && source.stack_read && extra.lines.empty() && loads.size()==1;
        if (missing_base) loads.front().assumptions.merge(source.assumptions);
        result.scope=std::move(extra.scope);
        source.assumptions.note(result,image);
        // A loop update may already be the last local definition and
        // reach itself through a back edge. Keep both roles on one row.
        // Do not shift a deferred load's index or fold a candidate.
        const auto local=result.lines.size();
        const bool loop=local && loads.empty() && g.cfg->may_repeat && !g.code.overlapping &&
            source.candidate_from==UINT32_MAX && std::ranges::find(prefix.path(),result.lines.back().rva)!=prefix.path().end();
        for (auto &row : extra.lines) {
            if (loop && result.lines[local-1].rva==row.rva) {
                auto &prior=result.lines[local-1];
                if (prior.reader_entry==row.reader_entry && prior.text==row.text &&
                    prior.needs_array_bounds==row.needs_array_bounds) {
                    prior.text+=" [loop-carried]";
                    continue;
                }
            }
            if (result.lines.size()>=limit) { result.limited=true; break; }
            result.lines.push_back(std::move(row));
        }
    }
    if (!loads.empty() && function_entry && g.code.partial.empty() && !g.code.overlapping && !image.go_code(range.start))
        joined_stack(g,image,range.start,loads,result,limit,missing_base);
    if (unwind && mode==NativeMode::Origin && source.stack_read && source.stack_read->row<result.lines.size())
        prior_pad_writes(g,image,range.start,result.lines[source.stack_read->row].rva,*source.stack_read,result,limit);
    for (const auto &run:repeats) {
        for (auto &row:result.lines) if (row.rva==run.last)
            row.text+=" ("+std::to_string(run.count)+" consecutive, first +0x"+hex_rva(run.first)+")";
    }
    source.qualify(result);
    annotate(result);
    return result;
}

NativeAnswer FlowSession::local(FlowRange range, std::uint32_t target, NativeMode mode,
                                std::string_view reg, unsigned limit, bool function_entry,const FunctionCode *recent,bool terse,
                                const ExceptionPaths *paths) {
    return local_evidence(state->image,state->control_flow(range,recent,paths),range,target,mode,reg,limit,function_entry,terse);
}

static NativeAnswer guard_evidence(const Image &image,FlowAnalysis &g,GpuMode gpu,FlowRange range,
                                   std::uint32_t target,unsigned limit,unsigned skip,bool compact);

struct ExternalRoots {
    std::uint32_t sole,first;
    bool from_jump;
};

static std::optional<ExternalRoots> external_roots(const FlowAnalysis &graph,FlowRange range,std::uint32_t target,
        std::span<const std::uint32_t> direct_entries,std::vector<std::uint32_t> *slot_roots) {
    const auto dest=graph.cfg->block_at(target);
    if (dest==missing) return {};
    // Preserve the protected range/filter for a unique root. The first
    // encountered pad may itself have another incoming handler path.
    std::vector<unsigned> pending{dest};
    std::vector<bool> seen(graph.cfg->blocks.size());
    seen[dest]=true;
    unsigned count=0;
    std::uint32_t sole_entry=0,first=target;
    bool from_jump=false;
    const bool stop_at_trap=slot_roots || graph.code.partial.find("interrupt transfer")!=std::string::npos;
    for (std::size_t i=0;i<pending.size();++i) {
        const auto block=pending[i];
        const auto ip=graph.code.ops[graph.cfg->blocks[block].first].ip;
        if (ip==range.start) return {};
        first=std::min(first,ip);
        if (stop_at_trap) {
            // An unrelated slot can terminate at a trap. No selected
            // path may depend on resuming execution past an interrupt.
            for (auto n=graph.cfg->blocks[block].first;n<=graph.cfg->blocks[block].last;++n) {
                const auto &op=graph.code.ops[n];
                if (block==dest && op.ip==target) break;
                if (op.interrupt) return {};
            }
        }
        if (graph.cfg->external(block)) {
            ++count;
            sole_entry=ip;
            if (slot_roots) slot_roots->push_back(ip);
            if (std::ranges::binary_search(direct_entries,ip)) from_jump=true;
        }
        for (auto pred:graph.cfg->predecessors(block)) {
            if (seen[pred]) continue;
            seen[pred]=true;
            pending.push_back(pred);
        }
    }
    if (!count) return {};
    return ExternalRoots{count==1 ? sole_entry : 0,first,from_jump};
}

FlowAnalysis *FlowSession::State::secondary_graph(FlowRange range,std::span<const std::uint32_t> entries,bool slots,
                                                 const ExceptionPaths *paths) {
    if (!range.end || entries.empty() || entries.size()>4096 || !std::is_sorted(entries.begin(),entries.end()) ||
        entries.front()<=range.start || entries.back()>=*range.end) return {};
    auto &saved=handlers;
    const bool overlay=!slots && paths && paths->trusted() && !paths->paths.empty();
    if (!saved || saved->range!=range || table_view!=slots || bool(saved->graph->cfg->exceptions)!=overlay ||
        !std::ranges::equal(saved->graph->cfg->entries,entries)) {
        // Decode all roots in a common address space to catch overlapping
        // instructions, including edges from a higher-address handler.
        const auto bytes=extent(image,range,0);
        // The normal entry also runs in this graph. It can exhaust a
        // small operand walk before a single handler is even visited.
        // Bound the compact listing by the existing per-view byte cap.
        constexpr std::size_t max_bytes=2u*1024*1024;
        // A conditional table query only certifies paths composed of
        // ordinary branches after the selected slot. Inferring a second
        // transfer here would silently add another selector condition.
        auto listing=discover(image,range,bytes,{},max_bytes/sizeof(Op),image.contiguous_code(range.start,bytes.size()),
                              !slots,false,TransferView::Edges,nullptr,entries);
        if (listing.ops.empty() || listing.overlapping || listing.resume ||
            !listing.call_entries.empty() || listing_bytes(listing)>max_bytes) return {};
        if (slots) {
            // A sibling can stop at an indirect jump or a trap. Keep
            // decode errors and truncated paths out of this view.
            for (std::string_view rest=listing.partial;!rest.empty();) {
                const auto comma=rest.find(", ");
                const auto reason=rest.substr(0,comma);
                if (reason!="unresolved indirect jump" && reason!="interrupt transfer") return {};
                if (comma==rest.npos) break;
                rest.remove_prefix(comma+2);
            }
            // This reduced graph omits the primary graph's indirect
            // successors. Do not reinterpret any of their instructions.
            const auto &primary=function_for(range).code.ops;
            auto known=primary.begin();
            for (const auto &op:listing.ops) {
                while (known!=primary.end() && known->ip<op.ip && op.ip-known->ip>=known->length) ++known;
                if (known==primary.end()) break;
                if (op.ip!=known->ip && (known->ip<op.ip || known->ip-op.ip<op.length)) return {};
            }
        } else if (!listing.partial.empty() && listing.partial!="unresolved indirect jump" &&
                   listing.partial!="interrupt transfer" && listing.partial!="table bounds proven on known paths only" &&
                   !padded_flow_exit(image,range,listing)) return {};
        auto view=std::make_unique<FunctionView>();
        view->range=range;
        view->code=std::move(listing);
        view->graph=std::make_unique<FlowAnalysis>(view->code,origin,
            std::make_shared<FunctionCFG>(view->code,overlay ? paths->graph_edges() : nullptr,range,entries));
        for (auto ip:entries) if (view->graph->cfg->block_at(ip)==missing) return {};
        saved=std::move(view);
        table_view=slots;
    }
    return saved->graph.get();
}

std::optional<FlowSession::SecondaryAnchor> FlowSession::secondary_anchor(FlowRange range,
        std::span<const std::uint32_t> entries,std::uint32_t target,std::span<const std::uint32_t> jumps,
        const ExceptionPaths *paths) {
    const auto *g=state->secondary_graph(range,entries,false,paths);
    if (!g) return {};
    const auto roots=external_roots(*g,range,target,jumps,nullptr);
    if (!roots) return {};
    // A page beginning at a higher address cannot follow jumps
    // below its start. Keep the entry attribution, but decode the
    // common part without importing any one predecessor's state.
    auto block=g->cfg->block_at(target);
    // A known path still certifies the instructions within this
    // block. Other, open paths preclude a unique entry attribution.
    if (!g->code.partial.empty())
        return SecondaryAnchor{g->code.ops[g->cfg->blocks[block].first].ip,0,roots->from_jump,true};
    if (roots->sole && roots->first==roots->sole)
        return SecondaryAnchor{roots->sole,roots->sole,roots->from_jump};
    while (!g->cfg->external(block) && !g->cfg->call_entry(block,range.start)) {
        const auto parents=g->cfg->predecessors(block);
        if (parents.size()!=1 || parents.front()>=block) break;
        const auto &prior=g->code.ops[g->cfg->blocks[parents.front()].last];
        if (prior.interrupt || prior.flow==Flow::Conditional) break;
        block=parents.front();
    }
    return SecondaryAnchor{g->code.ops[g->cfg->blocks[block].first].ip,roots->sole,roots->from_jump};
}

std::optional<NativeAnswer> FlowSession::secondary_local(FlowRange range,std::span<const std::uint32_t> entries,
                      std::uint32_t target,std::optional<NativeMode> mode,std::string_view reg,unsigned limit,unsigned skip,
                      std::uint32_t &sole_entry,std::span<const std::uint32_t> direct_entries,bool compact,
                      std::vector<std::uint32_t> *slot_roots,const ExceptionPaths *paths) {
    const auto &image=state->image;
    auto *joint=state->secondary_graph(range,entries,slot_roots!=nullptr,paths);
    if (!joint) return {};
    auto &graph=*joint;
    const bool conditional=graph.code.partial=="table bounds proven on known paths only";
    if (conditional && mode==NativeMode::Explain) return {};
    const auto roots=external_roots(graph,range,target,direct_entries,slot_roots);
    if (!roots) return {};
    if (!mode) return NativeAnswer{};
    sole_entry=graph.code.partial=="unresolved indirect jump" ||
               graph.code.partial=="interrupt transfer" || conditional ? 0 : roots->sole;
    if (mode==NativeMode::Explain) {
        // Only an actual incoming branch can extend normal CALL coverage.
        // A landing pad alone requires the separate protected-call proof.
        if (!roots->from_jump && !slot_roots) return {};
        // With several independent roots there may be no unique setup
        // or next body row. Keep only the jointly verified direct CALL.
        const auto &ops=graph.code.ops;
        const auto it=std::lower_bound(ops.begin(),ops.end(),target,
            [](const auto &op,auto ip){return op.ip<ip;});
        const auto raw=image.at(target,true);
        if (raw.size()<5 || raw[0]!=0xe8 || it==ops.end() || it->ip!=target || it->flow!=Flow::Call || it->length!=5 ||
            it->target==missing || image.at(it->target,true).empty()) return {};
        NativeAnswer out;
        if (!skip && limit) out.lines.push_back({target,"call +0x"+hex_rva(it->target)});
        return out;
    }
    if (mode==NativeMode::Guards) return guard_evidence(image,graph,state->mode,range,target,limit,skip,compact);
    const bool unwind=!slot_roots && direct_entries.empty();
    return local_evidence(image,graph,range,target,*mode,reg,limit,false,compact,unwind);
}

// A repeated register is a constraint only when neither straight-line
// segment can replace it. A different register or a branch leaves the
// relation unknown. The resulting route always remains conditional.
static bool unchanged_index(const Image &image,std::span<const Op> ops,std::uint32_t start,
                            std::uint32_t end,int reg) {
    if (!start || start>end || end-start>192 || reg<0 || reg>=16) return false;
    const auto root=ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,static_cast<ZyanU8>(reg));
    auto it=std::lower_bound(ops.begin(),ops.end(),start,[](const Op &op,auto ip){return op.ip<ip;});
    while (start<end) {
        if (it==ops.end() || it->ip!=start || it->flow!=Flow::Next || it->interrupt) return false;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
        if (!intel_decoder().read_data(image.at(start,true),ins,args) || ins.length!=it->length) return false;
        for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &op=args[i];
            if (op.type==ZYDIS_OPERAND_TYPE_REGISTER && (op.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
                ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,op.reg.value)==root) return false;
        }
        start+=it->length;
        ++it;
    }
    return start==end;
}

// A requested instruction may live in a table arm that the primary
// graph deliberately excludes. Check the already advertised physical
// slots in a separate multi-entry graph. These roots never become
// unqualified edges, verified owners, or parents of a later xref.
std::optional<NativeAnswer> FlowSession::conditional_local(FlowRange range,std::uint32_t target,std::optional<NativeMode> mode,
                        std::string_view reg,unsigned limit,unsigned skip,bool compact) {
    if (!range.end || target<=range.start || target>=*range.end) return {};
    const auto &image=state->image;
    const auto &code=state->function_for(range).code;
    if (code.conditional_tables.empty() || code.overlapping || code.resume || reached(code,target)) return {};
    if (mode==NativeMode::Explain) {
        const auto bytes=image.at(target,true);
        if (bytes.size()<5 || bytes[0]!=0xe8) return {};
    }
    struct ArmSlot {
        std::uint32_t ip,jump,index,load;
        int selector;
        unsigned via=missing;
    };
    std::vector<ArmSlot> choices;
    std::vector<std::uint32_t> entries;
    xref::FilePointers pointers(image);
    // Two adjacent tables may both consist of in-function displacements.
    // Stop automatic discovery at the next known base even if it was
    // loaded earlier in the code. Explicit [index] queries still evaluate
    // the encoded expression independently.
    std::vector<std::uint32_t> bases;
    for (const auto &[jump,table]:code.conditional_tables)
        if (table.base && !table.conditional_base) bases.push_back(table.base);
    for (const auto &[jump,table]:code.switches)
        if (table.pointer_base) bases.push_back(table.pointer_base);
    std::sort(bases.begin(),bases.end());
    auto preview_count=[&](std::uint32_t base,const DispatchPreview &preview) {
        const auto next=std::upper_bound(bases.begin(),bases.end(),base);
        return next==bases.end() ? preview.count : std::min<unsigned>(preview.count,(*next-base)/4);
    };
    unsigned left=xref::relative_preview;
    for (const auto &[jump,table]:code.conditional_tables) {
        if (!table.base || table.conditional_base || table.function.first!=range.start || table.function.second!=*range.end) continue;
        const auto count=preview_count(table.base,table.preview);
        if (count>left) return {};
        left-=count;
        for (std::uint32_t i=0;i<count;++i) {
            if (!table.preview.candidate(i)) continue;
            const auto ip=xref::conditional_target(image,pointers,table.function,table.base,code.ops,i);
            if (!ip || *ip<=range.start || *ip>=*range.end || reached(code,*ip)) continue;
            entries.push_back(*ip);
            choices.push_back({*ip,jump,i,table.preview.index_load,table.preview.selector});
        }
    }
    if (entries.empty()) return {};
    std::sort(entries.begin(),entries.end());
    entries.erase(std::unique(entries.begin(),entries.end()),entries.end());
    std::vector<std::uint32_t> roots;
    std::uint32_t sole=0;
    auto out=secondary_local(range,entries,target,mode,reg,limit,skip,sole,{},compact,&roots);
    // Only failed point queries can spend more work on another table.
    // Each new slot carries a witness from the previous layer. Never add
    // these conditional edges to the primary graph or xref index.
    unsigned first=0,work=32768,probes=32,levels=0;
    while (!out && left && probes && levels++<4 && state->table_view && state->handlers &&
           state->handlers->range==range && state->handlers->graph->cfg->entries==entries) {
        const auto &graph=*state->handlers->graph;
        const auto &ops=graph.code.ops;
        if (ops.size()>work || graph.cfg->block_at(target)!=missing) return {};
        work-=static_cast<unsigned>(ops.size());
        std::vector<std::uint32_t> sites;
        std::vector<std::vector<unsigned>> sources;
        for (const auto &op:ops) {
            if (op.flow!=Flow::IndirectJump || reached(code,op.ip) ||
                std::ranges::any_of(choices,[&](const auto &s){return s.jump==op.ip;})) continue;
            if (!probes) return {};
            --probes;
            std::vector<std::uint32_t> via;
            if (!external_roots(graph,range,op.ip,{},&via)) continue;
            std::sort(via.begin(),via.end());
            std::vector<unsigned> incoming;
            for (unsigned i=first;i<choices.size();++i) {
                const auto at=choices[i].ip;
                if (at!=op.ip && std::binary_search(via.begin(),via.end(),at)) incoming.push_back(i);
            }
            if (incoming.empty()) continue;
            sites.push_back(op.ip);
            sources.push_back(std::move(incoming));
        }
        if (sites.empty()) return {};
        auto tables=relative_arm_tables(image,{range.start,*range.end},ops,entries,sites);
        if (tables.empty()) return {};
        for (const auto &table:tables) bases.push_back(table.base);
        std::sort(bases.begin(),bases.end());
        first=static_cast<unsigned>(choices.size());
        for (const auto &table:tables) {
            const auto count=preview_count(table.base,table.preview);
            if (count>left) return {};
            left-=count;
            const auto site=std::lower_bound(sites.begin(),sites.end(),table.jump);
            if (site==sites.end() || *site!=table.jump) return {};
            // Prefer the same physical index when possible. If the same
            // selector survives both straight-line segments, require it.
            std::array<unsigned,xref::relative_preview> same;
            same.fill(missing);
            unsigned other=missing;
            for (auto id:sources[site-sites.begin()]) {
                const auto &parent=choices[id];
                same[parent.index]=id;
                if (other==missing && (parent.selector!=table.preview.selector ||
                    !unchanged_index(image,ops,parent.load,parent.jump,parent.selector) ||
                    !unchanged_index(image,ops,parent.ip,table.preview.index_load,parent.selector)))
                    other=id;
            }
            for (std::uint32_t i=0;i<count;++i) {
                const auto via=same[i]==missing ? other : same[i];
                if (via==missing || !table.preview.candidate(i)) continue;
                const auto ip=xref::conditional_target(image,pointers,{range.start,*range.end},table.base,ops,i);
                if (!ip || *ip<=range.start || *ip>=*range.end || reached(code,*ip) || reached(graph.code,*ip)) continue;
                entries.push_back(*ip);
                choices.push_back({*ip,table.jump,i,table.preview.index_load,table.preview.selector,via});
            }
        }
        if (first==choices.size()) return {};
        // Decode all roots together to catch overlaps between levels.
        std::sort(entries.begin(),entries.end());
        entries.erase(std::unique(entries.begin(),entries.end()),entries.end());
        roots.clear();
        out=secondary_local(range,entries,target,mode,reg,limit,skip,sole,{},compact,&roots);
    }
    if (!out || !out->error.empty() || roots.empty()) return {};
    // A physical word can evaluate to the requested byte without any
    // instruction leading there. Such a slot alone cannot certify its
    // own starting boundary. It remains available via explicit [index].
    if (roots.size()==1 && roots.front()==target) return {};
    if (mode==NativeMode::Explain && roots.size()==1 && roots[0]<target) {
        auto page=explain_function(image,roots[0],range.end,*mode,limit,skip,nullptr,true,nullptr,
                                   {false,compact,target,{},true});
        if (page.error.empty()) out=std::move(page);
    }
    std::sort(roots.begin(),roots.end());
    if (!out->scope.empty()) out->scope+="; ";
    if (first) {
        // One physically connected route suffices to locate the instruction.
        // The report must not imply the selectors are independent or that
        // this is the only route. Follow strictly earlier parent indices.
        auto found=std::find_if(choices.begin()+first,choices.end(),[&](const ArmSlot &s) {
            return s.ip!=target && std::binary_search(roots.begin(),roots.end(),s.ip);
        });
        if (found==choices.end()) return {};
        std::vector<unsigned> chain;
        for (auto id=static_cast<unsigned>(found-choices.begin());id!=missing;id=choices[id].via)
            chain.push_back(id);
        out->scope+="conditional slot path ";
        for (auto it=chain.rbegin();it!=chain.rend();++it) {
            if (it!=chain.rbegin()) out->scope+=" -> ";
            const auto &s=choices[*it];
            out->scope+="+0x"+hex_rva(s.jump)+"["+std::to_string(s.index)+"]";
        }
        out->scope+="; selector ranges unproven";
        return out;
    }
    out->scope+="conditional slot ";
    std::erase_if(choices,[&](const auto &slot) {
        return !std::binary_search(roots.begin(),roots.end(),slot.ip);
    });
    // The map and each table are traversed in display order. Preserve
    // sparse indices, including any holes caused by remapping.
    unsigned runs=0;
    for (std::size_t i=0;i<choices.size();) {
        if (runs==4) {out->scope+=", ..."; break;}
        if (runs++) out->scope+=", ";
        const auto jump=choices[i].jump;
        out->scope+="+0x"+hex_rva(jump)+"[";
        do {
            const auto first=choices[i++].index;
            while (i<choices.size() && choices[i].jump==jump && choices[i].index==choices[i-1].index+1) ++i;
            out->scope+=std::to_string(first);
            if (first!=choices[i-1].index) out->scope+=".."+std::to_string(choices[i-1].index);
            if (i==choices.size() || choices[i].jump!=jump || runs==4) break;
            out->scope+=',';
            ++runs;
        } while (true);
        out->scope+=']';
    }
    out->scope+="; selector range unproven";
    return out;
}

static void case_indices(std::string &text,const SwitchTable &table,const auto &selected) {
    text+='[';
    unsigned runs=0,other=0;
    for (unsigned i=0;i<table.targets.size();) {
        if (!selected(table.targets[i])) {++i; continue;}
        const auto start=i++;
        while (i<table.targets.size() && selected(table.targets[i])) ++i;
        if (runs>=8) {other+=i-start; continue;}
        if (runs++) text+=',';
        text+=std::to_string(start);
        if (i>start+1) text+=".."+std::to_string(i-1);
    }
    if (other) text+=",... +"+std::to_string(other)+" slots";
    text+=']';
}

static std::string case_guard(const GuardResult &result,const Choice &choice,const SwitchTable &table,
                              std::uint32_t target) {
    const auto first=std::lower_bound(result.arms.begin(),result.arms.end(),std::pair{choice.block,0u});
    const auto last=std::upper_bound(first,result.arms.end(),std::pair{choice.block,UINT32_MAX});
    std::string text=choice.direct_entry ? "direct " : choice.before_retest ? "before retest " : "";
    text+=choice.table_entry ? "case " : "via case ";
    if (!table.selector.empty()) text+=table.selector+"@+0x"+hex_rva(table.compare)+" ";
    if (choice.table_entry) {
        case_indices(text,table,[&](auto address){return address==target;});
        if (last-first==1) return text;
        text+=" via ";
    }
    case_indices(text,table,[&](auto address) {
        if (address==target) return false;
        if (last-first==1) return first->second==address;
        return std::binary_search(first,last,std::pair{choice.block,address});
    });
    return text;
}

static NativeAnswer guard_evidence(const Image &image,FlowAnalysis &g,GpuMode gpu,FlowRange range,
                                   std::uint32_t target,unsigned limit,unsigned skip,bool compact) {
    NativeAnswer out;
    const auto dest = g.cfg->block_at(target);
    out.scope = "known intrafunction paths to +0x" + hex_rva(target);
    if (!g.code.partial.empty())
        out.scope += "; partial: " + g.code.partial;
    if (dest == missing) {
        out.scope += "; target not reached at an instruction boundary";
        return out;
    }
    auto &result = g.reverse(dest,gpu);
    auto &choices = result.choices;
    if (target==range.start && choices.empty() && !skip)
        out.scope+=entry_read_note(g,image,range);
    const auto first = std::min<std::size_t>(skip, choices.size());
    const auto last = first + std::min<std::size_t>(limit, choices.size() - first);
    if (first<last) result.order_through(last);
    out.limited = last < choices.size();
    out.lines.reserve(last-first);
    const auto context=!range.end && !g.code.overlapping ? range.start : UINT32_MAX;
    for (auto i = first; i < last; ++i) {
        const auto &c = choices[i];
        const auto &b = g.cfg->blocks[c.block];
        const auto &op = g.code.ops[b.last];
        if (op.flow==Flow::IndirectJump) {
            const auto entry=g.code.ops[g.cfg->blocks[dest].first].ip;
            out.lines.push_back({op.ip,case_guard(result,c,g.code.switches.at(op.ip),entry),context});
            continue;
        }
        auto text=std::string(c.direct_entry ? "direct " : c.before_retest ? "before retest " : "");
        BranchDecision decision;
        const auto evidence=branch_writers(g,image,c.block,b.last,range.start,2,&decision,compact ? &c : nullptr);
        if (decision.predicate) {
            text+=evidence.lines.front().text;
            out.lines.push_back({op.ip,std::move(text),context});
            continue;
        }
        text+=c.taken ? "taken: " : "fall-through: ";
        text+=format_flow_instruction(image,op.ip,op.length,direct(op));
        if (decision.taken)
            text+=(*decision.taken==c.taken ? " ; fixed edge" : " ; impossible edge")+decision.basis();
        for (const auto &line:evidence.lines)
            text+=" ; +0x"+hex_rva(line.rva)+" "+line.text;
        if (evidence.limited) text+=" ; more flag sources";
        if (!evidence.lines.empty() && (evidence.scope.find("unresolved")!=evidence.scope.npos ||
                                       evidence.scope.find("budget")!=evidence.scope.npos)) text+=" ; other flag sources unknown";
        out.lines.push_back({op.ip, std::move(text),context});
    }
    return out;
}

NativeAnswer FlowSession::guards(FlowRange range, std::uint32_t target, unsigned limit, unsigned skip,
                                 const FunctionCode *recent,bool compact,const ExceptionPaths *paths) {
    auto answer=guard_evidence(state->image,state->control_flow(range,recent,paths),state->mode,range,target,limit,skip,compact);
    state->trim();
    return answer;
}

void collect_split_landing_pads(const Image &image,FlowRange range,ExceptionPaths &paths) {
    const auto bytes=extent(image,range,0);
    SplitLandingPads split;
    const auto listing=discover(image,range,bytes,{},peer_instruction_limit,
        image.contiguous_code(range.start,bytes.size()),true,false,TransferView::Edges,&paths,{},&split);
    if (listing.overlapping || listing.switch_limited || listing.ops.empty()) {
        paths.split_incomplete=true;
        return;
    }
    if (listing.resume) split.incomplete=true;
    split.append(paths);
}

FlowListing discover_local_body(const Image &image,FlowRange range,unsigned budget,unsigned input_tables,
                                LocalBody kind,const ExceptionPaths *cleanups) {
    if (!range.end || *range.end<=range.start || !budget) return {};
    if (cleanups && (kind!=LocalBody::Direct || !cleanups->gnu_roots || !cleanups->cleanup_only))
        return {};
    const auto bytes=extent(image,range,0);
    return discover(image,range,bytes,{},budget,image.contiguous_code(range.start,bytes.size()),
                    input_tables!=0,false,TransferView::Edges,cleanups,{},nullptr,input_tables,kind);
}

bool close_input_tables(const Image &image,FlowListing &out,std::uint32_t start,std::uint32_t end,
                        unsigned gpr,std::uint32_t maximum,unsigned &work) {
    if (!work || end<=start || image.function_range(start)!=std::pair{start,end}) return false;
    if (gpr!=UINT32_MAX && (abi_at(image,start).id!=AbiId::Win64 || win64_abi.ordinal(gpr)<0))
        return false;
    const SwitchInput input{gpr,maximum,work};
    const FlowRange range{start,end};
    const auto bytes=extent(image,range,0);
    auto body=discover(image,range,bytes,{},work,image.contiguous_code(start,bytes.size()),
                       true,false,TransferView::Edges,nullptr,{},nullptr,{},LocalBody::Direct,&input);
    if (body.ops.empty() || body.ops.front().ip!=start || body.ops.back().ip>=end ||
        !body.partial.empty() || body.resume || body.overlapping || body.malformed || body.truncated ||
        body.apx || !body.call_entries.empty() || body.switches.empty()) return false;
    for (const auto &[ip,table]:body.switches)
        if (!table.indexed_cases() || !input_switch_local(table,start,end,true)) return false;
    out=std::move(body);
    return true;
}

FlowListing peer_listing(const Image &image,FlowRange range,const ExceptionPaths *cleanups) {
    const auto bytes=extent(image,range,0);
    return discover(image,range,bytes,{},peer_instruction_limit,image.contiguous_code(range.start,bytes.size()),
                    true,false,TransferView::Edges,cleanups);
}

FlowListing field_listing(const Image &image,FlowRange range) {
    const auto bytes=extent(image,range,0);
    return discover(image,range,bytes,{},field_listing_limit,image.contiguous_code(range.start,bytes.size()),
                    true,false,TransferView::Edges);
}
} // namespace dfa::native
