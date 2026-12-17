#pragma once
#include "native_image.hpp"
#include "native_decode.hpp"
#include "native_xmm.hpp"
#include "dfa/native_query.hpp"
#include <memory>

namespace dfa::native {
// Each writer records only the flags it established for the queried branch.
// Distinct incoming paths can supply different writers for the same flag.
struct BranchFlags {
    struct Writer { NativeLine line; ZyanU32 mask; ZydisMnemonic mnemonic; bool conditional=false; };
    ZydisMnemonic consumer;
    ZyanU32 required;
    std::vector<Writer> writers;
    bool unresolved=false;
    bool explicit_x87=false; // only the user's explicit Branch view
    unsigned conditional_x87_writers=0;
    explicit BranchFlags(const ZydisDecodedInstruction &ins)
        : consumer(ins.mnemonic),required(ins.cpu_flags ? ins.cpu_flags->tested : 0) {}
    struct ZeroResult {
        ZydisRegister root;
        std::uint32_t next;
        bool stable=true, proven=false;
    };
    ZyanU32 scan(const Image &image,std::uint32_t ip,ZyanU32 pending,ZeroResult *zero=nullptr);
    NativeLine describe(const Image &image,const Writer &writer) const;
};
struct OriginAssumptions {
    bool callee_save=false, call_frame=false, unwind_frame=false;
    void merge(const OriginAssumptions &other) {
        callee_save|=other.callee_save; call_frame|=other.call_frame; unwind_frame|=other.unwind_frame;
    }
    void note(NativeAnswer &out,const Image &image) const {
        auto append=[&](std::string_view tag) {if (out.scope.find(tag)==out.scope.npos) out.scope+=tag;};
        if (callee_save) append(image.sysv_abi() ? "; assumes SysV callee-save" : "; assumes Win64 callee-save");
        if (call_frame) append(image.sysv_abi() ? "; assumes SysV call frame" : "; assumes Win64 call frame");
        if (unwind_frame) append("; assumes PE unwind frame");
    }
};
struct ReturnPaths;
// One bounded cache per flow session. Its entries describe instructions
// and direct call effects, never the values flowing through a caller.
struct OriginCache {
    struct Data;
    std::unique_ptr<Data> data;
    OriginCache();
    ~OriginCache();
};
struct OriginScan {
    struct Context {
        OriginCache *cache=nullptr;
        bool separate_inputs=false;
    } context;
    OriginScan()=default;
    explicit OriginScan(OriginCache &owner) : context{&owner} {}
    explicit OriginScan(const OriginScan *outer) : context(outer ? outer->context : Context{}) {}
    // The exact byte slice of a load whose full frame was outside the
    // linear history. A query for AH can need just byte 1 of a MOV.
    struct StackRead {
        unsigned row,bits,byte;
        bool only_callee_literal=false;
        std::uint32_t literal_call=UINT32_MAX;
    };
    std::optional<StackRead> stack_read;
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
    // Owned only by the current top-level Flow Origin query. No child
    // trace or cached target owns a caller's physical memory operand.
    struct RhsAddress {
        std::uint32_t writer=UINT32_MAX,operation,call;
        ZydisRegister dst,src;
        std::int32_t displacement;
    };
    RhsAddress *rhs_address=nullptr;
    // Only the current explicit Origin use may carry its unique CFG ingress.
    struct ExchangeEdge { std::uint32_t branch,first; bool taken; };
    std::optional<ExchangeEdge> exchange_edge;
    // Single use-local arithmetic operand, not a callee input summary.
    struct OperandJoin {
        std::uint32_t operation=UINT32_MAX, first=UINT32_MAX;
        std::string_view reg,role;
        unsigned missing=0;
        bool other_unresolved=false;
    };
    OperandJoin *operand_join=nullptr;
    // One exact XMM low-byte-range source, as an index in this query's
    // supplied predecessor span (never a global or cross-callee key).
    struct VectorCopy { unsigned position, id, lanes; };
    std::optional<VectorCopy> *vector_copy=nullptr;
    std::vector<StackInput> *stack_operands=nullptr;
    std::vector<StackInput> *xmm_stack_inputs=nullptr;
    std::vector<OperandInput> *operand_inputs=nullptr;
    std::string_view pending;
    std::vector<XmmPart> xmm_pending;
    unsigned xmm_lanes=0;
    bool pending_base = false;
    bool first_write_only = false;
    bool collect_zero_bits = false;
    std::uint64_t zero_bits = 0;
    bool select_literal_complement = false;
    bool possible_return = false;
    // Opt-in only for the existing compare-time first-write child.
    bool allow_compare_call_origin = false;
    bool capture_compare_call = false;
    std::uint32_t compare_call_at = UINT32_MAX;
    bool expand_select = true;
    bool expand_operands = true;
    bool join_call_inputs = true;
    bool expand_returns = false;
    // Exact top-level shuffle lane transfer; replay does not expand calls.
    bool allow_shuffle_sources = false;
    bool used_shuffle_sources = false;
    // Top-level explicit XMM Origin on a closed entry block only.
    bool packed_qword_sources = false;
    // Opt-in on the top-level explicit Origin request only; not inherited.
    bool report_partial_returns = false;
    std::uint32_t scalar_spill_block=UINT32_MAX;
    std::uint32_t scalar_return_block=UINT32_MAX;
    bool allow_owned_stack_witness = false;
    // Only the top-level explicit Origin query is admitted. A direct
    // local entry can bypass the selected branch-predecessor history.
    bool allow_unambiguous_local_sources = false;
    std::uint32_t rdx_source_block=UINT32_MAX;
    ReturnPaths *return_path = nullptr;
    bool callee_entry=false, expand_comparison=true, partial_comparison=false;
    bool needs_stack_path = false;
    bool needs_operand_paths = false;
    OriginAssumptions assumptions;
    bool uncertain = false;
};

struct FlowInstruction;
struct StackBlock {
    std::span<const FlowInstruction> code;
    std::uint64_t parents=0;
};
struct StackOrigin {
    struct Store {
        NativeLine line;
        ZydisRegister reg;
        bool immediate;
    };
    struct CalleeLiteral {
        std::uint64_t value;
        std::uint32_t call,writer;
    };
    std::optional<CalleeLiteral> literal;
    std::vector<Store> stores;
    std::string incoming;
    bool assumes_call_frame=false;
};
// Block 0 contains the read. The other blocks form its predecessor closure.
std::optional<StackOrigin> stack_origin(const Image &image,std::uint32_t entry,std::span<const StackBlock> blocks,
                                        unsigned load,const OriginScan::StackRead &read,unsigned &remaining,OriginCache &cache,
                                        bool callee_literal=false);

struct LoopEffect {
    bool proved = false;
    std::optional<NativeLine> update;
};

LoopEffect loop_register_effect(const Image &image, std::span<const std::uint32_t> path, std::string_view reg);
NativeAnswer local_query(const Image &image, NativeMode mode, std::uint32_t begin, std::uint32_t use,
                         std::string_view reg, std::uint32_t limit,
                         std::optional<std::span<const std::uint32_t>> path = {}, bool reaches_entry = false,
                         OriginScan *origin = nullptr);
}
