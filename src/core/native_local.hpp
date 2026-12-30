#pragma once
#include "native_image.hpp"
#include "native_decode.hpp"
#include "native_xmm.hpp"
#include "dfa/native_query.hpp"
#include <array>
#include <memory>

namespace dfa::native {
struct AbiBudget;
// An already resolved local entry. Every normal exit must return with a
// balanced stack, and the body must have no writes through memory aliases.
// The result is the physical register mask, or zero for an incomplete proof.
unsigned readonly_leaf_untouched(const Image &,std::uint32_t entry,AbiBudget &);

// One cache per caller analysis. A slot collision can only make the
// next proof slower. It never changes the mask or its logical cost.
class DirectLeafCache {
    struct Entry {
        std::uint32_t target=0;
        unsigned untouched=0,cost=0;
    };
    std::array<Entry,64> slots{};
public:
    static constexpr unsigned max_work=193; // entry plus the bounded instruction walk
    unsigned lookup(const Image &,std::uint32_t ip,const ZydisDecodedInstruction &,unsigned &work);
};

// On normal fall-through, these string operations must have drained
// the count, including the case that it was already zero. CMPS and
// SCAS may stop on the result of the comparison instead.
inline bool exhausted_counter(const ZydisDecodedInstruction &ins,ZydisRegister reg) {
    if (reg!=ZYDIS_REGISTER_RCX || ins.address_width!=64 || !(ins.attributes&ZYDIS_ATTRIB_HAS_REP) ||
        ins.meta.category!=ZYDIS_CATEGORY_STRINGOP) return false;
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_MOVSB: case ZYDIS_MNEMONIC_MOVSW: case ZYDIS_MNEMONIC_MOVSD: case ZYDIS_MNEMONIC_MOVSQ:
    case ZYDIS_MNEMONIC_STOSB: case ZYDIS_MNEMONIC_STOSW: case ZYDIS_MNEMONIC_STOSD: case ZYDIS_MNEMONIC_STOSQ:
    case ZYDIS_MNEMONIC_LODSB: case ZYDIS_MNEMONIC_LODSW: case ZYDIS_MNEMONIC_LODSD: case ZYDIS_MNEMONIC_LODSQ:
        return true;
    default: return false;
    }
}

// Each writer records only the flags it established for the queried branch.
// Distinct incoming paths can supply different writers for the same flag.
struct MicroIR;
struct FunctionCode;
struct BranchFlags {
    struct Writer { NativeLine line; ZyanU32 mask; ZydisMnemonic mnemonic; bool enhanced_compare=false; };
    ZydisMnemonic consumer;
    ZyanU32 required;
    std::vector<Writer> writers;
    // An unknown CF need not prevent proving a compound predicate from
    // ZF alone. Exclude each flag missing along any incoming path.
    ZyanU32 unresolved=0;
    explicit BranchFlags(const ZydisDecodedInstruction &ins)
        : consumer(ins.mnemonic),required(ins.cpu_flags ? ins.cpu_flags->tested : 0) {}
    ZyanU32 scan(const Image &image,std::uint32_t ip,ZyanU32 pending,std::uint32_t *states=nullptr,
                 const MicroIR *program=nullptr,const FunctionCode *leaf=nullptr);
    NativeLine describe(const Image &image,const Writer &writer,const FloatOperands &values={}) const;
};
struct OriginAssumptions {
    bool callee_save=false, call_frame=false, unwind_frame=false, normal_return=false, array_bounds=false;
    void merge(const OriginAssumptions &other) {
        callee_save|=other.callee_save; call_frame|=other.call_frame; unwind_frame|=other.unwind_frame;
        normal_return|=other.normal_return;
        array_bounds|=other.array_bounds;
    }
    void note(NativeAnswer &out,const Image &image) const {
        auto append=[&](std::string_view tag) {if (out.scope.find(tag)==out.scope.npos) out.scope+=tag;};
        if (callee_save) append(image.sysv_abi() ? "; assumes SysV callee-save" : "; assumes Win64 callee-save");
        if (call_frame) append(image.sysv_abi() ? "; assumes SysV call frame" : "; assumes Win64 call frame");
        if (unwind_frame) append("; assumes PE unwind frame");
        if (normal_return) append("; assuming normal return");
        if (array_bounds) append("; assumes local array bounds");
    }
};
struct BoundReturn;
// One bounded cache per flow session. Its entries describe instructions
// and direct call effects, never the values flowing through a caller.
struct OriginCache {
    struct Data;
    std::unique_ptr<Data> data;
    OriginCache();
    ~OriginCache();
    const MicroIR &micro_ir();
};
struct FunctionCFG;
struct OriginDefinitions {
    std::vector<NativeLine> lines;
    OriginAssumptions assumptions;
    bool unknown=false,bounded=false,incoming=false;
    std::vector<unsigned> barriers;
};
struct SSARegister;
unsigned origin_join_work(const FunctionCFG &cfg);
OriginDefinitions origin_definitions(const FunctionCFG &cfg,OriginCache &cache,const Image &image,
        unsigned before,std::uint32_t entry,std::string_view reg,bool known_entry,unsigned &remaining,
        bool show_candidates=false,SSARegister *subject=nullptr);
struct StackOrigin;
struct OriginScan {
    struct Context {
        OriginCache *cache=nullptr;
        bool separate_inputs=false;
        // Same-function scalar facts and decodes only. An operand
        // cannot acquire the explicit caller's alias assumptions.
        const FunctionCFG *graph=nullptr;
        // Borrowed only by an immediate callee evidence query.
        const FunctionCode *leaf=nullptr;
    } context;
    OriginScan()=default;
    explicit OriginScan(OriginCache &owner) : context{&owner} {}
    explicit OriginScan(const OriginScan *outer) : context(outer ? outer->context : Context{}) {}
    // The exact byte slice of a load whose full frame was outside the
    // linear history. A query for AH can need just byte 1 of a MOV.
    struct StackRead {
        unsigned row,bits,byte;
        // Explicit memory queries read at the point just before an
        // instruction. Ordinary reads still use its decoded memory operand.
        std::optional<std::int32_t> offset{};
        bool vector_load=false;
        ZydisRegister base=ZYDIS_REGISTER_RSP;
    };
    std::optional<StackRead> stack_read;
    // Optional continuation for an explicit query in its own flow graph.
    // A nested callee or a speculative predecessor path must never inherit it.
    struct JoinedInputs {
        // Returns the number of possible immediate writes. Subsequent
        // rows are supporting evidence only. Zero leaves rows unchanged.
        virtual unsigned definitions(std::uint32_t use,std::string_view reg,unsigned room,
                                     std::vector<NativeLine> &rows,OriginAssumptions &assumptions)=0;
        virtual bool stack(std::uint32_t use,const StackRead &read,unsigned room,std::string &note,
                           std::vector<NativeLine> &rows,OriginAssumptions &assumptions,bool &unknown)=0;
    protected:
        ~JoinedInputs()=default;
    };
    JoinedInputs *joined=nullptr;
    // The predecessor walk sorts independent observations by address.
    // Carry the display order of a producer group with its consumer.
    struct Attachment {unsigned first,count; std::uint32_t use;};
    std::vector<Attachment> *attachments=nullptr;
    bool report_vector_stack_slice=false;
    // Explicit register queries can attach the fields of a complete
    // stack read. Nested operand and inference scans do not inherit it.
    StackOrigin *stack_fields=nullptr;
    struct StackInput {
        std::int64_t offset;
        unsigned bits;
        bool operator==(const StackInput &) const = default;
    };
    struct OperandInput {
        std::string role;
        std::uint32_t evidence;
        ZydisRegister reg;
        StackInput slot{};
        bool comparison=true;
    };
    struct PointerLoad {ZydisRegister base; std::int64_t displacement; unsigned bits; bool supplies_base;};
    std::optional<StackInput> entry_stack;
    std::optional<PointerLoad> pointer_load;
    std::vector<StackInput> *stack_operands=nullptr;
    std::vector<StackInput> *xmm_stack_inputs=nullptr;
    std::vector<OperandInput> *operand_inputs=nullptr;
    // The next writer must cross a call whose preservation depends on
    // staying within the local array. Do not taint unrelated operands.
    bool pending_bounds=false;
    std::string_view pending;
    std::vector<XmmPart> xmm_pending;
    unsigned xmm_lanes=0,xmm_guarded=0;
    // Only an explicit register query can switch from a GPR to the
    // vector source of a transfer. Nested operands do not inherit it.
    bool follow_xmm=false, xmm_bits=false;
    // Only a complete straight-line entry-to-RET query can also use
    // the integer leaf's proof of a multiply/shift result.
    std::shared_ptr<const FunctionCFG> complete_return;
    // Shared, bounded SSA lookups for an explicit register query.
    JoinedInputs *query_inputs=nullptr;
    bool pending_base = false;
    // Leading full GPR definitions remain evidence even when an earlier
    // input, memory value or the other operand cannot be established.
    unsigned defined_prefix = 0;
    bool first_write_only = false;
    // A call-site proof can inspect the preceding frame, but this step
    // must leave earlier register definitions to the SSA query.
    bool only_call = false;
    // Only the explicit query owns this caller graph. Do not propagate
    // it through nested callee views or speculative operand scans.
    const FunctionCFG *caller_cfg=nullptr;
    // Presentation-only continuation behind an explicit, unresolved
    // save. Never inherited by operand, vector or nested call queries.
    bool show_candidates=false,several_calls=false;
    unsigned candidate_from=UINT32_MAX;
    static constexpr std::string_view condition=" [if reached and preserved]";
    static bool same_line(const NativeLine &a,const NativeLine &b) {
        return a.rva==b.rva && a.reader_entry==b.reader_entry && a.text==b.text &&
               a.needs_array_bounds==b.needs_array_bounds;
    }
    static bool reuse(std::span<NativeLine> shown,const NativeLine &row) {
        for (auto &old:shown)
            if (old.rva==row.rva && old.reader_entry==row.reader_entry && old.text==row.text) {
                old.needs_array_bounds|=row.needs_array_bounds;
                return true;
            }
        return false;
    }
    void qualify(NativeAnswer &out) const {
        constexpr std::string_view all=" [if reached and preserved by all calls]";
        for (auto i=candidate_from;i<out.lines.size();++i) {
            auto &text=out.lines[i].text;
            if (text.ends_with(all)) continue;
            const bool nested=text.ends_with(condition);
            if (nested) text.resize(text.size()-condition.size());
            text+=nested || several_calls ? all : condition;
        }
        if (candidate_from!=UINT32_MAX && out.scope.find("unresolved")==out.scope.npos)
            out.scope+="; callee preservation unproved, earlier source unresolved";
    }
    bool possible_return = false;
    bool expand_select = true;
    bool expand_operands = true;
    bool join_call_inputs = true;
    bool expand_returns = false;
    // Opt-in on the top-level explicit Origin request only; not inherited.
    bool report_partial_returns = false;
    const BoundReturn *returned = nullptr;
    bool callee_entry=false, expand_comparison=true, partial_comparison=false;
    bool needs_stack_path = false;
    bool needs_operand_paths = false;
    OriginAssumptions assumptions;
    bool uncertain = false;
};

struct FlowInstruction;
struct StackBlock {
    std::span<const FlowInstruction> code;
    std::vector<unsigned> parents{};
    // Only used by earlier_stack_writes. An exceptional edge leaves
    // this prefix through its final call, never its normal successor.
    bool unwinds=false;
    // One straight-line block ending at the read. The forward pass
    // includes the read, the reverse pass only the preceding writes.
    static constexpr unsigned single_read_work(unsigned load) { return 2*load+1; }
};
struct StackOrigin {
    struct Store {
        struct Literal { std::uint32_t ip; std::uint64_t value; };
        NativeLine line;
        ZydisRegister reg;
        std::optional<Literal> literal;
        unsigned vector_lanes=0; // 32-bit lanes of the register at the store.
        std::string_view extended{};
    };
    bool normalize_stores();
    std::vector<Store> stores;
    std::string incoming;
    bool assumes_call_frame=false;
    std::int64_t incoming_address=0; // Offset from the entry RSP, when incoming is set.
};
// History across an exception boundary is evidence of previous writes,
// never a reaching definition suitable for a call prototype or expression.
struct EarlierStackWrites {
    std::vector<StackOrigin::Store> stores;
    std::vector<NativeLine> aliases;
    std::vector<std::uint32_t> calls;
};
std::optional<EarlierStackWrites> earlier_stack_writes(const Image &image,std::uint32_t entry,
        std::span<const StackBlock> blocks,unsigned load,const OriginScan::StackRead &read,
        unsigned &remaining,OriginCache &cache);
std::optional<OriginScan::StackRead> stack_operand(std::string_view name);
bool valid_origin_operand(std::string_view name);
struct BaseRelation {
    enum class Step { Unseen, Earlier, Established, Unknown };
    std::int64_t offset=INT64_MIN;
    bool assumes_call_frame=false;
    bool lower_bound=false;
    Step step=Step::Unseen;
    Step scan(const Image &image,std::span<const FlowInstruction> code,OriginCache &cache);
};
// A direct RSP store followed only by disjoint RSP writes and writes
// through RBP. The latter are disjoint if RBP-RSP reaches minimum.
struct FrameStore {
    unsigned index;
    std::int64_t minimum;
};
std::optional<FrameStore> frame_store(const Image &image,std::span<const std::uint32_t> path,
    const OriginScan::StackRead &read,OriginCache &cache);

// An explicit query may retain a narrower low part or the predicate
// behind a stored boolean. Inference callers require the full value.
struct StackPortion {
    unsigned bits=0;
    bool predicate=false;
    bool split=false; // Disjoint parts on one path, never alternative stores.
    std::optional<NativeLine> flags;
};
// An RBP-relative displacement is usable only when the path establishes
// its frame coordinates, both for explicit queries and for branch loads.
std::optional<StackOrigin> stack_path_origin(const Image &image,std::span<const std::uint32_t> path,
    const OriginScan::StackRead &read,OriginCache &cache,
    std::int64_t initial_bp=INT64_MIN,StackPortion *portion=nullptr);
// The ordinary graph is borrowed for the duration of one lookup.
// Exhaustion always clears remaining, including during predecessor indexing.
std::optional<StackOrigin> stack_origin(const Image &image,const FunctionCFG &cfg,std::uint32_t entry,
    std::uint32_t ip,const OriginScan::StackRead &read,unsigned &remaining,OriginCache &cache,
    unsigned *nearby=nullptr);
// Block 0 contains the read. The other blocks form its predecessor closure.
std::optional<StackOrigin> stack_origin(const Image &image,std::uint32_t entry,std::span<const StackBlock> blocks,
                                        unsigned load,const OriginScan::StackRead &read,unsigned &remaining,OriginCache &cache);

struct LoopEffect {
    unsigned header,initial;
    std::optional<NativeLine> update;
};

std::optional<LoopEffect> induction_effect(const Image &image,const FunctionCFG &cfg,
    std::uint32_t entry,unsigned header,std::string_view reg,unsigned &remaining);
NativeAnswer branch_instruction(const Image &image,std::uint32_t ip,bool compact,ZydisDecodedInstruction *decoded=nullptr);
NativeAnswer origin_query(const Image &image, std::uint32_t begin, std::uint32_t use,
                         std::string_view reg, std::uint32_t limit,
                         std::optional<std::span<const std::uint32_t>> path = {}, bool reaches_entry = false,
                         OriginScan *origin = nullptr);
}
