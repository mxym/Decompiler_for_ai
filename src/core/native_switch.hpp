#pragma once
#include "native_image.hpp"
#include "dfa/native_query.hpp"
#include <array>
#include <map>
#include <memory>

namespace dfa::native {
// Local uses just the decoded sequence and immutable tables. It must
// never start a function walk or consult callees for an exit proof.
// Closure builds private candidates for a joint proof, never a public table.
// Inputs keeps physical slot order for the proof, and queues each
// destination once in address order. It never needs display pages.
enum class SwitchView { Cases, Destinations, Local, Closure, Inputs };
// A disp32-only table has no base register to prove or carry around a loop.
inline constexpr unsigned fixed_switch_base=16;
struct SwitchTable {
    std::uint32_t compare;
    std::optional<std::uint32_t> otherwise;
    std::uint32_t proof_start;
    std::string selector;
    std::vector<std::uint32_t> targets;
    std::uint32_t alternate_entry = 0; // An actual entry beyond proof_start, if present.
    bool partial_paths = false;
    bool prefix = false;
    // A checked local label can start decoding without asserting that
    // this jump has an unconditional edge to it in the reverse index.
    bool roots_only = false;
    bool local_complete = false; // Checked every local successor.
    bool case_order = false; // The vector is indexed by the physical selector.
    // Immutable pointer words checked through the full selector mask.
    // The non-pointer suffix supplies no additional local destination.
    unsigned masked_extent = 0;
    // Local alternatives beyond the displayed prefix can invalidate
    // argument aliases. They are not additional cases or xref evidence.
    std::vector<std::uint32_t> other_local;
    // Physical extent stays independent of selector aliases and of the
    // deduplicated destination view used by the reverse index.
    std::uint32_t pointer_base=0, pointer_slots=0;
    unsigned distinct_targets = 0;
    // First subscript of each subsequent eight-group output row.
    std::vector<std::uint32_t> case_pages;
    struct Destination { std::uint32_t ip, count, last_case; };
    // Preserve discovery order and incoming edge counts when many cases alias.
    std::vector<Destination> aliases;
    // A branch may skip a hoisted LEA if the local selector proof still
    // executes, or enter after a separate guard on the same selector.
    // If the selector is copied after the guard, every path must still
    // execute that copy. Recheck the actual subscript at the later load.
    struct Loop {
        std::uint32_t header,load,address;
        unsigned index,base;
        bool copied=false;
        // If the signed displacement is relative to a separate code
        // label, closure must also re-check its value at the addition.
        std::uint32_t sum=0,origin=0;
        unsigned origin_reg=16;
        bool operator==(const Loop &) const = default;
    };
    std::optional<Loop> loop;
    template<class Visit> void each_transfer(Visit visit) const {
        if (aliases.empty()) {
            for (auto ip:targets) visit(ip,1u);
        } else {
            for (const auto &dest:aliases) visit(dest.ip,dest.count);
        }
    }
    bool stack_candidate=false; // always provisional, even with one static initializer per slot
    bool possible() const { return alternate_entry || partial_paths || stack_candidate; }
    // A complete physical table can still have local alternatives not
    // represented by a slot. Only a closed domain proves all successors.
    bool full_table() const { return !possible() && !prefix && !roots_only && !targets.empty(); }
    bool closed_cases() const { return full_table() && other_local.empty(); }
    bool indexed_cases() const { return case_order && closed_cases(); }
    bool checked_local_domain() const { return prefix && local_complete && !alternate_entry; }
    void append_pointer_targets(std::string &out) const;
    // Exact instructions whose memory operands were proven to read
    // immutable table data. Other loads in the block remain observable.
    std::uint32_t table_load=0,remap_load=0;
    // Full-register input at the first indexed read, before any remap.
    unsigned subscript=16;
    // Range of the validated, contiguous table. Kept separately from
    // pointer_slots, since relative offsets also admit local proofs.
    std::uint32_t backing=0,backing_bytes=0;
    // Populated once in a completed function map. A region intersects a
    // dispatch if the first jump at or beyond its start has an earlier
    // proof anywhere in its suffix, even with non-monotone proof starts.
    std::uint32_t suffix_start=UINT32_MAX;
};
// A private input audit is never a source for the function-wide index.
// An optional caller fact constrains only the low 32 bits at this entry.
struct SwitchInput {
    unsigned gpr;
    std::uint32_t maximum;
    unsigned &work;
    bool take(unsigned cost=1) const {
        if (cost>work) { work=0; return false; }
        work-=cost;
        return true;
    }
};
struct FlowInstruction;
inline constexpr std::string_view stack_dispatch_assumption="[XOR arms assume unchanged slots/frame/base/mask]";
bool has_stack_dispatch(const std::map<std::uint32_t,SwitchTable> &);
void qualify_stack_dispatch(NativeAnswer &,const std::map<std::uint32_t,SwitchTable> &,bool assembly=false);
void qualify_stack_dispatch(NativeAnswer &);
bool keep_closed_dispatch(const Image &,const std::map<std::uint32_t,SwitchTable> &,
                          std::span<const FlowInstruction>,std::span<const std::uint32_t> overlaps);
// True only if an unproved selector domain is the sole reason for a
// partial listing. An alternate entry or a missing edge forbids replay.
bool switch_coverage(const Image &image,std::map<std::uint32_t,SwitchTable> &tables,std::string &partial,
                     std::uint32_t first,std::uint32_t last,std::span<const std::uint32_t> exits={},
                     const SwitchInput *input=nullptr);

unsigned relative_preview_slots(const Image &,std::uint32_t after,std::uint32_t end,
                                std::uint32_t table,unsigned count);

// Maximum full-register subscript before an indexed frame access.
// Keep only these small records once the control-flow walk finishes.
struct FrameIndices {
    struct Access { std::uint32_t ip; unsigned reg,maximum=UINT32_MAX; };
    std::vector<Access> accesses;
    bool tried=false;
    unsigned maximum(const Image &,std::uint32_t first,std::uint32_t end,std::uint32_t ip,
                     unsigned reg,const std::map<std::uint32_t,SwitchTable> &known);
};

struct SwitchBound {
    std::uint32_t base, maximum;
    bool partial;
    std::uint32_t taken_entry=0;
    // The extended walk excludes no index from zero through maximum.
    bool dense=false;
    // An incoming guard narrows the full register. The resulting interval
    // starts at one, so slot zero can only be used as an alias.
    bool guarded_nonzero=false;
    // A finite set of literal inputs is smaller than 0..maximum.
    bool sparse=false;
};
// A whole-function walk can also establish bounds at sibling loads.
// Keep only converged facts, scoped to the current function and table set.
struct SwitchFacts {
    struct Workspace;
    std::unique_ptr<Workspace> work;
    // Worker-local graph state, shared completed proofs for a frozen image.
    struct Memo;
    std::shared_ptr<Memo> memo;
    void prepare_memo();
    std::uint32_t version=0;
    enum class Scope { Index, Function, Scratch };
    Scope scope;
    // At most four complete initializer scans in one ordinary body
    // walk, shared with retries. An exhausted walk retains an open JMP.
    static constexpr unsigned stack_scan_ops=512,stack_slots=64;
    unsigned stack_budget=4*stack_scan_ops;
    const SwitchInput *input=nullptr;
    explicit SwitchFacts(Scope scope=Scope::Index);
    void adding(const SwitchTable &table);
    ~SwitchFacts();
    void clear_walk();
    bool exits_only(std::span<const std::uint32_t> targets) const;
};
// Re-prove every subscript in one runtime extent after all global
// predecessors are fixed. Return the decoded starts for the entry audit.
bool verified_switch_body(const Image &,std::uint32_t start,std::uint32_t end,
                          const std::map<std::uint32_t,SwitchTable> &,std::vector<std::uint8_t> &,
                          unsigned &work);
// The reverse index sees a single ordered table before visiting its arms.
bool closed_switch_loop(const Image &,std::uint32_t start,std::uint32_t jump,SwitchTable &table,SwitchFacts *facts);
// An unknown tail can still separate a local call preparation from
// later control flow. Never turn this proof into a known jump target.
bool switch_call_writes(const Image &image,const std::map<std::uint32_t,SwitchTable> &tables,
                        std::string_view partial,std::uint32_t start,std::uint32_t end);
// Only a candidate until switch_coverage checks the entire recovered graph.
bool possible_spill_loop(const Image &image,std::uint32_t start,std::uint32_t end,std::uint32_t jump,
                         const SwitchTable &table,const std::map<std::uint32_t,SwitchTable> *known);
std::optional<std::uint32_t> switch_base(const Image &image,std::uint32_t start,std::uint32_t end,
    std::uint32_t load,unsigned base,const std::map<std::uint32_t,SwitchTable> *known=nullptr,
    bool through_helpers=false,const SwitchInput *input=nullptr);
std::optional<SwitchBound> switch_bound(const Image &image,std::uint32_t start,std::uint32_t end,
    std::uint32_t load,std::uint32_t jump,unsigned index,unsigned base,std::span<const std::uint32_t> targets,
    const std::map<std::uint32_t,SwitchTable> *known=nullptr,bool probe=false,int checked=-1,
    SwitchFacts *facts=nullptr,unsigned field_limit=0);
// A conditional base can provide instruction labels only. Never
// install a switch or an xref from a bound returned by this query.
std::optional<SwitchBound> label_bound(const Image &,std::uint32_t start,std::uint32_t end,
    std::uint32_t load,std::uint32_t jump,unsigned index,unsigned base,std::span<const std::uint32_t> targets,
    const std::map<std::uint32_t,SwitchTable> *known,int spilled=-1);
using SwitchSequence = std::array<std::uint32_t,32>;
constexpr std::uint32_t switch_entry_window = 1024;
inline void note_switch_entry(std::map<std::uint32_t,SwitchTable> &tables, std::uint32_t target,
                              bool independent_call=false) {
    for (auto it=tables.lower_bound(target); it!=tables.end() && it->first-target<=switch_entry_window; ++it)
        if (target>it->second.proof_start) {
            auto &table=it->second;
            // Check all labels against the original proof boundary. Multiple
            // predecessors may converge before a selector is recomputed.
            if (table.loop && (independent_call || target>table.loop->header)) table.loop.reset();
            table.alternate_entry=std::max(table.alternate_entry,target);
        }
}
std::optional<SwitchTable> read_switch(const Image &image, std::span<const std::uint32_t> sequence,
                                       std::uint32_t start, std::uint32_t end, SwitchView view,
                                       const std::map<std::uint32_t,SwitchTable> *known=nullptr,
                                       SwitchFacts *facts=nullptr);

template<class Previous>
std::span<const std::uint32_t> switch_window(SwitchSequence &seq,std::uint32_t jump,std::uint32_t start,
                                             Previous previous) {
    auto i=seq.size()-1;
    seq[i]=jump;
    while (i) {
        const auto length=previous(seq[i]);
        if (!length || length>15 || length>seq[i]-start) break;
        const auto prior=seq[i]-length;
        seq[--i]=prior;
    }
    return std::span(seq).subspan(i);
}

std::optional<SwitchTable> stack_dispatch(const Image &,std::span<const std::uint32_t>,
                                          std::uint32_t start,std::uint32_t end,SwitchFacts &);
template<class Previous>
std::optional<SwitchTable> switch_at(const Image &image, std::uint32_t jump, std::uint32_t start,
                                     std::uint32_t end, Previous previous, SwitchView view=SwitchView::Cases,
                                     const std::map<std::uint32_t,SwitchTable> *known=nullptr,
                                     SwitchFacts *facts=nullptr) {
    SwitchSequence seq;
    const auto window=switch_window(seq,jump,start,previous);
    auto result=read_switch(image,window,start,end,view,known,facts);
    if (!result && view==SwitchView::Cases && facts && facts->scope==SwitchFacts::Scope::Function &&
        !image.legacy_text && facts->stack_budget)
        return stack_dispatch(image,window,start,end,*facts);
    return result;
}

struct FlowListing;
// gpr==UINT32_MAX requests an unconditional proof. On success the
// caller owns the listing and must keep it scoped to this input fact.
bool close_input_tables(const Image &,FlowListing &,std::uint32_t start,std::uint32_t end,
                        unsigned gpr,std::uint32_t maximum,unsigned &work);

// The ABI walk and the independent read audit must agree on locality.
// A provisional selector stays private until all entries have been seen.
bool input_switch_local(const SwitchTable &,std::uint32_t start,std::uint32_t end,bool nested);
bool close_input_switches(const Image &,std::map<std::uint32_t,SwitchTable> &,
                          std::uint32_t start,bool nested);
}
