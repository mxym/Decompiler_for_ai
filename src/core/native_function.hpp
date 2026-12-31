#pragma once

#include "native_image.hpp"
#include "native_call_inputs.hpp"
#include "native_decode.hpp"
#include "native_switch.hpp"
#include "native_flow.hpp"
#include "dfa/native_query.hpp"
extern "C" {
#include "Zydis.h"
}
#include <functional>
#include <map>
#include <array>
#include <list>
#include <memory_resource>
#include <tuple>

namespace dfa::native {
struct SysVCall;
namespace discovery {struct LayoutEvidence;}
struct FunctionCFG;
struct CFGExceptionEdges;
// The first exceptional exit must not hide an independent missing edge
// discovered later. A reason is emitted at most once per function.
inline void note_incomplete(std::string &partial,std::string_view reason) {
    if (partial.empty()) partial=reason;
    else if (partial.find(reason)==std::string::npos) partial.append(", ").append(reason);
}
struct TransferNote {
    std::string text;
    // A complete same-block MOV from an ordinary IAT slot. Keep this
    // separate from display-only alternatives and ABI qualifications.
    bool register_import=false;
    // Retain the actual targets for [*]. Never parse a formatted
    // transfer note to infer either the addresses or the condition.
    struct Choices {
        std::vector<std::uint32_t> targets;
        std::string first_if;
    };
    std::shared_ptr<const Choices> choices;
    std::size_t storage_bytes() const {
        return text.capacity()+(choices ? sizeof(Choices)+2*sizeof(void*)+
            choices->targets.capacity()*sizeof(std::uint32_t)+choices->first_if.capacity() : 0);
    }
};
using TransferNotes=std::map<std::uint32_t,TransferNote>;
using CallbackNotes=std::map<std::uint32_t,std::string>;
// All 256 pointer slots are immutable. The table register can
// additionally depend on preservation across calls.
struct ByteDispatch { std::uint32_t base; bool abi; };
using ByteTables=std::map<std::uint32_t,ByteDispatch>;
using JumpEdges=std::map<std::uint32_t,std::vector<std::uint32_t>>;
struct ConditionalTable {
    std::uint32_t base;
    DispatchPreview preview;
    FunctionRegions::Span function;
    bool conditional_base;
    std::vector<std::pair<std::uint32_t,std::uint32_t>> selected;
    std::uint64_t guarded_indices=0,abi_indices=0;
    std::uint32_t loop_load=0;
    std::vector<std::pair<std::uint8_t,std::uint8_t>> transitions;
};
std::uint64_t conditional_successor_rows(const Image &image,std::span<const FlowInstruction> arm,
    std::uint32_t entry,std::uint32_t load,std::uint32_t base,ZydisRegister table,ZydisRegister selector);
using ConditionalTables=std::map<std::uint32_t,ConditionalTable>;
inline Flow instruction_flow(const ZydisDecodedInstruction &ins,std::uint16_t subsystem) {
    const auto cat=ins.meta.category;
    if (cat==ZYDIS_CATEGORY_CALL) return Flow::Call;
    if (cat==ZYDIS_CATEGORY_COND_BR) return Flow::Conditional;
    if (cat==ZYDIS_CATEGORY_UNCOND_BR) return ins.raw.imm[0].is_relative ? Flow::Jump : Flow::IndirectJump;
    return terminal_instruction(ins,subsystem) ? Flow::Stop : Flow::Next;
}
inline void set_flow_target(FlowInstruction &op, std::int64_t delta, const Image &image) {
    const auto target = std::int64_t(op.ip) + op.length + delta;
    if (target >= 0 && target < image.pe.image_size)
        op.target = static_cast<std::uint32_t>(target);
}
inline FlowInstruction decoded_flow(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &ins) {
    const auto subsystem=image.pe.subsystem;
    const bool fast=windows_fastfail(ins,subsystem);
    FlowInstruction op{ip,UINT32_MAX,ins.length,instruction_flow(ins,subsystem),
                       ins.meta.category==ZYDIS_CATEGORY_INTERRUPT && !fast,fast};
    if (ins.raw.imm[0].is_relative &&
        (op.flow==Flow::Jump || op.flow==Flow::Conditional || op.flow==Flow::Call))
        set_flow_target(op,ins.raw.imm[0].value.s,image);
    return op;
}

struct AssemblyListing {
    std::vector<FlowInstruction> ops;
    TransferNotes transfers;
    std::string partial;
    std::uint32_t conditional_jump=0;
    std::optional<std::uint32_t> resume;
};
struct FlowListing : AssemblyListing {
    bool overlapping=false;
    bool apx=false;
    // Different arms can hit these independently, including before
    // another arm exhausts the instruction budget (resume).
    bool malformed=false, truncated=false;
    // Discovery itself was complete. Only the switch selector domain
    // is uncertain. Display and replay must retain that qualification.
    bool switch_limited=false;
    bool abi_edges=false;
    std::vector<std::uint32_t> labels, incoming;
    std::map<std::uint32_t, SwitchTable> switches;
    JumpEdges jumps;
    ByteTables byte_tables;
    std::vector<std::uint32_t> call_entries; // resolved indirect calls into this listing
    ConditionalTables conditional_tables; // exact selections plus an optional conditional preview
};
// Check the gap after a final NOP up to an independent runtime entry.
// This proves only that there is no additional local edge in that gap.
bool padded_runtime_exit(const Image &image,std::uint32_t entry,std::uint32_t end);
bool padded_runtime_exit(const Image &image,std::uint32_t entry,std::uint32_t end,
                         std::uint32_t last,unsigned length);
inline void append_transfer(const TransferNotes &notes,std::uint32_t ip,std::string &text) {
    if (const auto it=notes.find(ip); it!=notes.end()) text+=it->second.text;
}
using CallerLookup=std::function<NativeAnswer(std::uint32_t)>;
struct CallbackBinding {
    std::uint32_t target,caller;
    ZydisRegister record_arg=ZYDIS_REGISTER_NONE;
    bool optional=false;
    std::uint32_t table=0,factory=0;
    unsigned item=0;
};
bool consumes_record(const Image &image,std::uint32_t ip,ZydisRegister input,unsigned field);
void nested_callbacks(const Image &image,const FlowListing &code,std::uint32_t home,
                      std::uint32_t producer,std::uint32_t entry,std::span<const std::int64_t> offsets,
                      std::vector<CallbackBinding> &bindings);
std::vector<CallbackBinding> callback_bindings(const Image &image,FlowSession &flow,FlowRange range,
                                               std::uint32_t site,const CallerLookup &lookup);
CallbackNotes callback_notes(const Image &image,std::uint32_t entry,const FlowListing &code,
                             std::span<const std::uint32_t> sites,CallCases *cases=nullptr);
std::optional<NativeAnswer> target_page(const Image &image,FlowSession &flow,FlowRange range,std::uint32_t site,
                                        unsigned limit,unsigned skip,bool source_map);
enum class TransferView { Full, Edges };
struct RelativeArmTable {
    std::uint32_t jump,base;
    DispatchPreview preview;
};
std::vector<RelativeArmTable> relative_arm_tables(const Image &image,FunctionRegions::Span function,
        std::span<const FlowInstruction> ops,std::span<const std::uint32_t> entries,
        std::span<const std::uint32_t> sites);

struct TransferSummary {
    bool complete;
    std::uint32_t conditional_jump=0;
    // The Win64 caller walk may reuse all known jump edges. Any
    // additional ABI-dependent row repeats an existing destination.
    // No interior entry may come from an indirect call in this mode.
    bool abi_edges=false;
};
void append_conditional_jump(std::string &scope,std::uint32_t site);
TransferSummary function_transfer_notes(const Image &image,FunctionRegions &regions,std::span<const FlowInstruction> ops,
                             const std::map<std::uint32_t,SwitchTable> &switches,JumpEdges &jumps,
                             TransferNotes &notes,std::vector<std::uint32_t> &destinations,ByteTables *bytes=nullptr,
                             ConditionalTables *conditional=nullptr,std::vector<std::uint32_t> *call_entries=nullptr,
                             TransferView view=TransferView::Full,const FlowListing *parent=nullptr);
inline bool register_name(std::string_view name) {
    if (name.size()>5) return false;
    for (int i=ZYDIS_REGISTER_AL;i<=ZYDIS_REGISTER_R15;++i)
        if (name==ZydisRegisterGetString(ZydisRegister(i))) return true;
    return name.starts_with("xmm") || name.starts_with("ymm") || name.starts_with("zmm");
}

// A declaration can change the interpretation of an exact byte read.
// Keep bool separate: a truth conversion also loses nonzero patterns.
enum class ByteStorage : std::uint8_t { None, Signed, Unsigned, Boolean, Character };
inline bool raw_byte_equality(ByteStorage storage,std::uint64_t value) {
    return storage!=ByteStorage::None && (value>INT8_MAX || (value && storage==ByteStorage::Boolean));
}

struct OperandNames {
    std::string field;
    std::array<std::string,2> inputs;
    std::uint8_t floating_bits=0;
    // The named memory input gives its address base, not a local value.
    bool address_base=false;
    ByteStorage byte=ByteStorage::None;
};
struct FunctionOp {
    // Zydis initializes the instruction and every decoded visible operand.
    // Avoid zeroing all unused operand slots on each map insertion.
    FunctionOp() noexcept {}
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    std::optional<std::uint32_t> direct;
    ZyanU32 live_flags_after = 0;
    // Additional address fact only. Keep the encoded operands for asm,
    // register liveness and source queries in the same session.
    std::int32_t index_displacement = 0;
    FunctionOp *destination = nullptr;
    const OperandNames *names = nullptr;
    std::uint32_t incoming = 0;
    // Pass-local scratch, first for flag propagation, then call input joins.
    std::uint16_t flow_index = 0;
    std::uint8_t compare_back = 0;
    enum Pair : std::uint8_t { Single, Either, Bypass };
    std::uint8_t comparisons : 3 = 0;
    std::uint8_t tests_result : 1 = 0;
    Pair pair : 2 = Single;
    // A label in another rendering window has no local FunctionOp. It can
    // be named, but a local analysis must not follow it or assume a tail call.
    std::uint8_t remote_label : 1 = 0;
    bool linked() const { return destination || remote_label; }
    unsigned branch_edges() const { return pair==Either ? 2u : comparisons ? comparisons : 1u; }
    bool folded : 1 = false;
    bool hide_label : 1 = false;
    bool loop_head : 1 = false;
    bool loop_latch : 1 = false;
    bool guard : 1 = false;
    bool guard_end : 1 = false;
    bool inline_guard : 1 = false;
    bool no_return : 1 = false;
    bool non_branch_entry : 1 = false;
    // Only these roots have no direct CALL operand to replay.
    bool indirect_entry : 1 = false;
    bool index_checked : 1 = false;
    bool fixed_index : 1 = false;
    bool exit_stack : 1 = false;
    bool literal_pop : 1 = false; // Temporary during the call input walk.
    bool scalar_input : 1 = false; // A same-block low-lane arithmetic or comparison read.
    // An intact integer input, used either as a memory base or as an
    // exact-width register read. A zero slot keeps the physical register.
    std::array<std::uint8_t,2> object_inputs{};
    // Import reached on the taken edge of a detached conditional branch.
    // The instruction itself still targets the original block, not the IAT.
    std::uint32_t exit_import=0;

    FlowInstruction as_flow(std::uint32_t ip,std::uint16_t subsystem) const {
        return {ip,direct.value_or(UINT32_MAX),ins.length,instruction_flow(ins,subsystem),false,no_return};
    }
};

// An empty span with null data denotes a failed full decode. An instruction
// without data operands returns an empty span anchored at its cached array.
inline std::span<const ZydisDecodedOperand> data_operands(
    const Image &image,std::uint32_t ip,const FunctionOp &op,ZydisDecodedOperand (&all)[ZYDIS_MAX_OPERAND_COUNT]) {
    const auto &ins=op.ins;
    if (visible_data(ins)) return {op.ops,ins.operand_count_visible};
    ZydisDecodedInstruction decoded;
    const auto src=image.at(ip,true);
    if (src.size()<ins.length || !ZYAN_SUCCESS(ZydisDecoderDecodeFull(&intel_decoder().decoder,
        src.data(),ins.length,&decoded,all)) || decoded.length!=ins.length || decoded.mnemonic!=ins.mnemonic ||
        decoded.operand_count!=ins.operand_count || decoded.operand_count_visible!=ins.operand_count_visible) return {};
    return {all,decoded.operand_count};
}

struct FieldCall {
    struct Input {
        unsigned argument=0;
        std::int32_t offset=0;
        bool operator==(const Input &) const =default;
    };
    // A Win64 transfer with a stack slot on either side. Both indices
    // are physical, one-based positions. Source 0 denotes object_input.
    struct StackInput {
        unsigned position;
        Input source;
        bool operator==(const StackInput &) const =default;
    };
    std::uint32_t caller,ip,target;
    std::array<Input,6> inputs{};
    unsigned sites=1,depth=0,object_input=0; // 1-based callee position of the loaded object
    std::string object{},record{};
    std::vector<StackInput> stack{};
    bool additional=false;
};
// Session-local summaries of one bounded PE helper. Never cache a
// caller's transfer address, labels, typed operands or nested objects.
struct FieldCache {
    struct Item {
        std::uint32_t target=0;
        unsigned visited=0;
        bool limited=false;
        std::array<FieldCall::Input,6> inputs{};
        std::vector<NativeLine> rows;
        std::size_t ordinary=0;
        std::vector<FieldCall::StackInput> stack{};
    };
    std::vector<Item> slots;
    Item &at(std::uint32_t target) {
        if (slots.empty()) slots.resize(512);
        return slots[(target*0x9e3779b1u)>>23];
    }
};
struct FunctionBody;
struct FunctionCode;
NativeAnswer library_outline(const Image &image,const FunctionCode &code,FunctionBody &body,bool map);

struct FunctionCode {
    explicit FunctionCode(std::pmr::memory_resource *storage) : ops(storage) {}
    std::pmr::map<std::uint32_t, FunctionOp> ops;
    mutable std::shared_ptr<const FunctionCFG> cfg;
    std::shared_ptr<const CFGExceptionEdges> cfg_eh;
    // A naked --from at the same byte does not have the table entry proof.
    std::uint32_t switch_parent=UINT32_MAX;
    std::map<std::uint32_t,OperandNames> operand_names;
    // The expression evaluator loses individual load addresses. It may use
    // a cast only if every access to this argument/offset/width agreed.
    std::map<std::tuple<unsigned,std::uint32_t,unsigned>,std::string> field_casts;
    std::unique_ptr<Project> automatic_types;
    DebugTypes::ReturnHint return_hint;
    std::optional<std::vector<NativeLine>> observations;
    std::vector<FieldCall> field_calls;
    discovery::LayoutEvidence *layout_evidence=nullptr; // private fields query only
    std::string field_scope;
    bool field_limit=false;
    bool types_checked = false;
    bool object_bases = false, saved_bases = false;
    std::map<std::uint32_t, SwitchTable> switches;
    struct KnownCall {
        struct Literals {
            std::array<std::uint64_t,6> values{};
            unsigned mask=0,stack_addresses=0;
        };
        std::string name;
        unsigned omit=0,count=0,wide=0;
        std::uint32_t caller=0;
        std::array<std::uint8_t,6> forwarded{};
        std::uint8_t result_bits=0;
        bool show_target=false;
        // Physical inputs inferred from the target, for explain only.
        bool observed=false;
        // Complete local setup matching an ordinary named Win64 import.
        bool fixed_import=false;
        bool incomplete=false,sequence_setup=false;
        bool assumed_frame=false; // Nested bounds rely on Win64 frame ownership.
        std::uint8_t inputs=0,prepared=0;
        std::uint8_t bytes=0,words=0;
        std::uint8_t entry_reads=0;
        WinStackWidths stack{};
        struct PreparedValue {
            // Store retains a writer when the register no longer
            // names the submitted bits at the call.
            enum Kind : std::uint8_t { Missing,Number,Register,Vector,Address,Scalar,Store };
            Kind kind=Missing;
            // A physical write may cover more bytes than the callee read.
            std::uint8_t write_bits=0;
            bool single_source=false;
            // Even for a live Register, the source bytes are only
            // proved at this unique reaching store.
            std::uint32_t writer=0;
            std::uint64_t value=0;
            PreparedValue()=default;
            PreparedValue(Kind k,std::uint64_t v,std::uint8_t width=0):kind(k),write_bits(width),value(v) {}
            bool operator==(const PreparedValue &) const=default;
        };
        // Stack slots followed by the four Win64 scalar register positions.
        static constexpr unsigned xmm_base=WinStackWidths{}.size();
        using PreparedValues=std::array<PreparedValue,xmm_base+4>;
        std::shared_ptr<const PreparedValues> prepared_values;
        std::uint8_t vectors=0;
        // Physical vector stores into already consumed incoming stack slots.
        // These are separate evidence, never inferred positional arguments.
        std::uint8_t reused_slot_vectors=0;
        // Returned output pointers. This alone cannot establish an sret prototype.
        std::uint8_t result_buffer_candidates=0;
        std::uint8_t negative_literals=0;
        std::uint16_t stack_floating=0;
        std::shared_ptr<const Literals> literals;
        std::shared_ptr<const SysVCall> sysv;
    };
    std::map<std::uint32_t,KnownCall> known_calls;
    std::size_t sysv_bytes=0;
    TransferNotes transfers;
    JumpEdges jumps;
    ByteTables byte_tables;
    std::string partial;
    std::uint32_t conditional_jump=0;
    std::optional<std::uint32_t> bound, resume_rva;
    bool inferred = false;
    bool fragment = false;
    bool apx = false;
    bool windowed = false;
    bool window_incoming = false;
    bool has_targets = false, back_edge = false;
    bool overlap = false;
    enum class Breakpoints : std::uint8_t { Unknown, Final, Rejoined };
    Breakpoints breakpoints = Breakpoints::Unknown;
    bool switch_limited = false;
    bool abi_edges = false;
    bool switch_edges_closed = false;
    bool separate_cleanup = false;
    // With a closed table link_targets() counts every physical case edge
    // (including aliases). A pass must still prove its own entry and join
    // counts, and must not move the dispatch or split its selector proof.
    bool local_dispatch_closed() const {
        return switches.empty() || (switch_edges_closed && partial.empty() && !fragment && !overlap &&
                                    !windowed && !resume_rva);
    }
    bool intersects_dispatch(std::uint32_t begin,std::uint64_t end) const {
        if (end<=begin) return false;
        for (auto it=switches.lower_bound(begin);it!=switches.end();++it) {
            if (it->second.suffix_start!=UINT32_MAX) return it->second.suffix_start<end;
            if (it->second.proof_start<end) return true;
        }
        return false;
    }
    // A one-byte breakpoint may resume at the following instruction.
    // If it is already decoded, local comparisons have known inputs.
    // Scheduling and call grouping require stronger control-flow facts.
    bool guard_entries_known() const {
        return partial.empty() || (breakpoints!=Breakpoints::Unknown && !overlap && !fragment &&
                                   !resume_rva && switches.empty() && jumps.empty() && partial=="interrupt transfer");
    }
    bool local_branches_known() const {
        return breakpoints!=Breakpoints::Rejoined && guard_entries_known();
    }
};

std::optional<std::uint64_t> register_literal(const Image &image,const FunctionCode &code,std::uint32_t ip,
                                               const ZydisDecodedOperand &src,bool straight_line=false,
                                               bool *unchanged_entry=nullptr,unsigned *stack_offset=nullptr);
// Follow the low bits of a stored register back through pure copies.
// A full vector query starts at 128 bits. Only an actual scalar move
// may select a narrower floating view for a prior physical assignment.
struct StoredLiteral {
    ZydisRegister reg;
    unsigned bits;
    std::optional<std::uint64_t> value{};
    // True if an earlier definition is still needed. A blocked walk
    // stops with no value, even on an implicit or conditional write.
    bool trace(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &ins,
               std::span<const ZydisDecodedOperand> operands);
};
StoredLiteral nearby_xmm_literal(const Image &image,const FunctionCode &code,
    decltype(FunctionCode::ops)::const_iterator assignment);
std::optional<std::uint64_t> stored_register(const Image &image,const FunctionCode &code,
    decltype(FunctionCode::ops)::const_iterator store,bool verified_local=false);
struct CallWrites {
    std::array<std::uint32_t,4> gpr{},xmm{};
    // Local physical stores have their own budget. They don't grow
    // the saved per-callee input layout or imply an argument count.
    static constexpr unsigned store_count=24;
    std::array<std::uint32_t,store_count> stack{};
    // Only the selected call needs the final RSP-relative values.
    // Record the instruction assigning the actual argument register,
    // which need not be the LEA if the address travelled through MOVs.
    std::array<std::uint32_t,4> frame{},assigned{};
    unsigned addresses=0;
    // For a selected call, remember full register copies whose source
    // is still unchanged. Never forward one through a partial clobber.
    unsigned requested_copies=0,copied=0;
    // Reuse assigned[] for the final load, address or extension in a
    // selected register. A later clobber requires the original PC.
    unsigned computed=0,historical=0,unreached=0;
    // The caller checked the non-returning or padded exit. A
    // straight-line search still stops at every additional entry.
    bool verified_local=false;
    // Only direct physical GPR literals on the local path. Never used
    // to derive caller state, a stack location or a parameter list.
    bool path_literals=false;
    bool uses_base=false;
    unsigned base=0;
    unsigned vectors=0,slots=0;
    // Only a separately decoded cleanup may set a nonzero floor.
    std::uint32_t landing=0;
};
bool physical_input_expression(const FunctionOp &op);
FunctionCode::KnownCall::Literals nearby_call_literals(const Image &image,const FunctionCode &code,
    decltype(FunctionCode::ops)::const_iterator at,std::span<const ZydisRegister> slots,unsigned requested,
    CallWrites *writes=nullptr);
void resolve_index(const Image &image,FunctionCode &code,decltype(FunctionCode::ops)::iterator it);
std::string format_flow_instruction(const Image &image, std::uint32_t rva, unsigned length,
                                    std::optional<std::uint32_t> direct);
bool comparison_supported(const FunctionOp &op,ZydisMnemonic branch);
ZydisMnemonic branch_for_select(ZydisMnemonic mnemonic);
std::optional<std::string> register_extremum(ZydisMnemonic branch,unsigned bits,std::string left,std::string right,
                                             const std::string &yes,const std::string &no);
std::optional<std::string> comparison_condition(ZydisMnemonic operation, ZydisMnemonic branch, unsigned bits,
                                                std::string left, std::string right,
                                                std::optional<std::uint64_t> immediate={},bool inverse=false);
// A leaf rejects a CALL before inspecting its target. Direct bodies
// can include an unselected cold call, but never expand its callee.
enum class LocalBody { Leaf, Direct, Nested, Branches };
bool discover_local_body(const Image &image,std::uint32_t start,std::uint32_t end,FunctionCode &out,
                         unsigned budget,LocalBody kind);
// The direct input projection preserves the ordinary edge at every
// CALL until the consumer proves its stack state. A leaf stops on the
// first CALL and counts that instruction in its incomplete prefix.
// Nonlocal transfers stay at the boundary. Table candidates require a
// separate check of selector coverage before their facts can be used.
// Nested inputs require an unconditional selector. Verified cleanup
// entries are activated only by a covered call, never as normal edges.
// Branches shares a bounded prefix between the two arms of a conditional.
FlowListing discover_local_body(const Image &image,FlowRange range,unsigned budget,unsigned input_tables,
                                LocalBody kind=LocalBody::Direct,const ExceptionPaths *cleanups=nullptr);
bool independent_result(const FunctionCode &code,bool include_jumps=false,bool include_conditions=false);
std::optional<std::string> leaf_return(FunctionCode &code, std::uint32_t entry, bool sysv,
                                       std::vector<NativeLine> &fields,const Image *image=nullptr,
                                       unsigned declared_width=0,std::vector<NativeSourceMap> *sources=nullptr);
std::vector<NativeLine> field_stores(const FunctionCode &code,std::uint32_t entry,bool sysv,
                                     std::vector<NativeLine> *compact);
struct FloatingProjection;
struct FloatResult {
    unsigned bits=0;
    bool file_constants=false;
    std::shared_ptr<const FloatingProjection> projection;
    std::size_t storage_bytes() const;
};
unsigned floating_written(const FunctionOp &op,unsigned prior,unsigned width);
std::optional<std::string> float_leaf(const Image &image, const FunctionCode &code, std::uint32_t entry,
                                      FloatResult &result,std::vector<NativeLine> &fields,
                                      std::vector<NativeSourceMap> *sources=nullptr);
std::string ordered_float_condition(const FunctionOp &select,const std::string &a,const std::string &b);
struct ScalarProgram {
    std::vector<NativeLine> rows;
    NativeSourceMap sources;
    unsigned fp_bits=0,gpr_bits=0;
    bool file_constants=false;
};
ScalarProgram ordered_scalars(const Image &,const FunctionCode &,std::uint32_t start,FloatResult &);
// Rows refer to decoded instructions owned by this function's arena.
enum class BodyRowKind : std::uint8_t {
    Text, Statement, CallSetup, ForwardCall, ReturnValue, FloatReturn, Assembly, ShortAssembly, Vector,
    Update, PointerLoad, Copy, Stack, MoveList, Expression, Condition, LoadedCondition, FlagCondition, Select, SwitchPage, CaseUpdate
};
enum class RegionForm : std::uint8_t { None, If, Latch, While, Taken, ElseIf, WhileTaken, BreakIf, BreakUnless, ContinueIf, LatchUnless };
struct BodyRow {
    std::uint32_t rva;
    BodyRowKind kind;
    std::uint8_t count = 1;
    std::uint16_t compact_count = 1;
    bool compact : 1 = false;
    bool repeated_call : 1 = false;
    bool compact_label : 1 = false;
    bool ordered_label : 1 = false;
    bool saved_input : 1 = false;
    std::uint8_t preview_input : 3 = 0;
    std::uint8_t late_preview : 3 = 0; // Decoration after projection and layout.
    bool bare_exit : 1 = false;
    bool keep_effect : 1 = false; // preserve the writer when testing its flag or assigned value
    std::uint8_t indented = 0;
    RegionForm region = RegionForm::None;
    std::uint8_t result_bits = 0;
    // One-based chain of compact source-row IDs or physical transfer PCs
    // owned by an emitted full control-flow row.
    std::uint32_t source_rows = 0;
    union {
        // Conditional rows and compact JMP exits. A one-based row id,
        // never a pointer into a vector a layout pass could reallocate.
        std::uint32_t inline_action = 0;
        std::uint32_t first_case;
        // CaseUpdate only. A physical branch to the common continuation.
        std::uint32_t case_jump;
        // CallSetup only. One-based entry register per move (three bits).
        std::uint32_t entry_inputs;
    };
    // One-based link into FunctionBody::projected_sites. A compound
    // predicate can contain multiple calls and can move between layouts.
    std::uint32_t projected_calls = 0;
    const FunctionOp *op;
    std::string text;
    bool conditional() const {
        return kind==BodyRowKind::Condition || kind==BodyRowKind::LoadedCondition || kind==BodyRowKind::FlagCondition ||
               (kind==BodyRowKind::ShortAssembly && op->ins.meta.category==ZYDIS_CATEGORY_COND_BR);
    }
    // A condition starts at its first piece of evidence. The transfer
    // can be preceded by the comparison pairs and a two-load prefix.
    unsigned branch_lookahead() const {
        return 2u*op->comparisons+(kind==BodyRowKind::LoadedCondition && count>1 ? count-1u : 0u);
    }
    bool compact_exit() const { return bare_exit || result_bits; }
    bool has_action() const {
        return (kind==BodyRowKind::Condition || kind==BodyRowKind::LoadedCondition ||
                kind==BodyRowKind::FlagCondition) && inline_action;
    }
    // After a successful predicate projection, the comparison immediately
    // follows the CALL, even when the input row starts at argument setup.
    std::uint32_t predicate_call(const FunctionCode &code,const BodyRow *input) const {
        if (!input || !input->op || input->op->ins.mnemonic!=ZYDIS_MNEMONIC_CALL) return UINT32_MAX;
        auto it=code.ops.find(rva);
        if (it==code.ops.end() || it==code.ops.begin()) return UINT32_MAX;
        --it;
        return &it->second==input->op ? it->first : UINT32_MAX;
    }
    bool short_assembly() const { return kind==BodyRowKind::ShortAssembly && !compact_exit() && !op->names; }
    // ShortAssembly admits only direct Jcc with a known flag predicate.
    // Keep the compact opcode spelling until a structure needs its test.
    void structure(RegionForm form) {
        if (kind==BodyRowKind::ShortAssembly) kind=BodyRowKind::Condition;
        region=form;
    }
};
struct FunctionBody {
    std::vector<BodyRow> rows;
    struct EntryStackRead { std::uint32_t rva; std::int32_t offset; };
    // Coordinates for individual original reads, not a stack value or
    // a parameter layout. The decoded operands remain unchanged.
    std::vector<EntryStackRead> entry_stack_reads;
    // A verified register write and RET can be shared or written out at
    // individual exits. Decide only after seeing the loop layout.
    struct Cleanup {
        std::size_t label,write,ret; // write==ret for a single proven return expression
        bool fall,keep_label;
        std::vector<std::size_t> sites;
    };
    std::vector<Cleanup> cleanups;
    // Indirection for compact groups and elided frame bookkeeping.
    std::vector<std::size_t> compact_rows;
    // Optional full pseudocode layout. Its rows do not share mutable
    // spelling or pagination state with the compact explanation.
    std::vector<BodyRow> ordered_rows;
    // Sparse non-contiguous producers, keyed by the surviving instruction.
    // These are physical RVAs, independent of mutable compact row indices.
    std::map<std::uint32_t,std::vector<std::uint32_t>> ordered_inputs;
    // A comparison input or the false arm of a register select. The
    // condition itself is rendered after the region direction is chosen.
    struct OrderedOperand { ZydisRegister reg; std::string text; };
    std::map<std::uint32_t,OrderedOperand> ordered_operands;
    bool ordered_checked=false;
    // Rows moved into a conditional keep their physical RVA and a
    // different indentation. The address-ordered view stays untouched.
    std::vector<BodyRow> alternatives;
    // Retain identities across vector moves, joins and reordered arms.
    // Only an explicit mapping request allocates the links. Per-window
    // plans have at most 4096 input instructions.
    struct SourceLink { std::uint32_t input,previous; };
    std::vector<SourceLink> source_links;
    std::vector<SourceLink> ordered_control_sources;
    bool track_sources=false,sources_incomplete=false;
    void include_source(BodyRow &row,std::size_t id) {
        if (!track_sources) return;
        if (id>=UINT32_MAX || source_links.size()>=UINT32_MAX) {sources_incomplete=true;return;}
        source_links.push_back({static_cast<std::uint32_t>(id),row.source_rows});
        row.source_rows=static_cast<std::uint32_t>(source_links.size());
    }
    struct ProjectedCall { std::uint32_t site,previous,input,test; };
    std::vector<ProjectedCall> projected_sites;
    // Replaying a compact call must preserve all expressions consumed
    // by the original fold. Only full copies can use an entry origin.
    struct ProjectedSetup {
        std::uint32_t site;
        unsigned copies;
        std::array<std::string,6> inputs;
    };
    std::vector<ProjectedSetup> projected_setups;
    // Physical incoming values that reach a call unchanged. These
    // are local to the decoded body and never establish its prototype.
    struct CallOrigins {
        std::uint32_t ip;
        std::array<std::uint8_t,6> inputs{};
    };
    std::vector<CallOrigins> call_origins;
    std::uint32_t origins_through=0;
    // Capture the value at the store. The register may have been reused
    // by the time a focused query reaches the CALL.
    struct StoreOrigin {
        std::uint32_t ip;
        std::uint32_t writer=0; // zero until queried, UINT32_MAX if no common definition
        std::uint8_t copy=0;
        bool writer_saved=false;
    };
    std::optional<std::vector<StoreOrigin>> store_origins;
    struct CallFrames {
        std::uint32_t ip;
        std::uint32_t base=0;  // RBP relative to the call's RSP, with the same saved bit
        std::array<std::uint32_t,4> offsets{};
    };
    std::vector<CallFrames> call_frames;
    bool frames_checked=false;
    // The final physical writer common to all paths, collected only
    // for a selected call whose local argument walk stopped early.
    struct CallWriters {
        std::uint32_t ip;
        std::array<std::uint32_t,4> pcs{};
    };
    std::vector<CallWriters> call_writers;
    bool writers_checked=false;
    // Applies only to local writes presented by an explicit call query.
    std::optional<bool> call_exits;
    void project_call(BodyRow &row,std::uint32_t site,std::size_t input=UINT32_MAX,std::size_t test=UINT32_MAX) {
        if (site==UINT32_MAX) return;
        if (projected_sites.size()>=UINT32_MAX) {sources_incomplete=true;return;}
        projected_sites.push_back({site,row.projected_calls,static_cast<unsigned>(input),static_cast<unsigned>(test)});
        row.projected_calls=static_cast<std::uint32_t>(projected_sites.size());
    }
    bool projects(const BodyRow &row,std::uint32_t site) const {
        for (auto i=row.projected_calls;i;i=projected_sites[i-1].previous)
            if (projected_sites[i-1].site==site) return true;
        return false;
    }
    BodyRow &compact_at(std::size_t index) {
        return index<rows.size() ? rows[index] : alternatives[index-rows.size()];
    }
    // Selection, mapping and pagination must use the very same row
    // coordinates as the requested view, including reordered case arms.
    std::size_t view_size(bool compact) const {
        if (compact) return compact_rows.empty() ? rows.size() : compact_rows.size();
        return ordered_rows.empty() ? rows.size() : ordered_rows.size();
    }
    BodyRow &view_at(bool compact,std::size_t index) {
        if (compact && !compact_rows.empty()) return compact_at(compact_rows[index]);
        if (!compact && !ordered_rows.empty()) return ordered_rows[index];
        return rows[index];
    }
    std::size_t assembly_anchor_cost = 0;
    // Nonzero only when the body wraps from the primary region to a
    // lower-addressed fragment. The instruction map stays address ordered.
    std::uint32_t split_entry = 0;
    std::uint16_t stack_depth = 0;
    std::uint8_t candidate_bits = 0;
    // Rows saved at the beginning of a default explain page.
    std::uint8_t entry_savings = 0;
    bool inline_assembly = false;
    bool choice_layout = false;
    bool has_short_assembly = false;
    bool has_immediate_push = false;
    std::optional<bool> compact_assembly;
    bool uses_assembly(bool compact) const {
        return compact ? compact_assembly.value_or(inline_assembly || has_short_assembly) : inline_assembly;
    }
    bool alternatives_checked = false;
    bool dedent = false;
    std::optional<bool> prefer_assembly;
    // Final compact layout only: {head, latch}, {0,0} for no evidence.
    // Invalidated with the body, not shared across images or fragments.
    std::optional<std::array<std::uint32_t,2>> preview_cycle;
    // Most requests can share one plan. When explain has proved a
    // comparison dead across calls, keep the explicit flag writes in
    // decompile on an independent entry of the same bounded LRU.
    bool separate_views = false;
};
void compact_results(const Image &image,const FunctionCode &code,FunctionBody &body,
                     std::span<const std::uint32_t> hidden);
std::string status_return(const BodyRow &write,ZydisRegister forwarded=ZYDIS_REGISTER_NONE);
void inline_cleanups(const Image &image,const FunctionCode &code,FunctionBody &body,
                     std::span<const FunctionBody::Cleanup> cleanups);
void bind_stack_inputs(const Image &image,const Project &types,FunctionCode &code);
void compact_frame(const Image &image,const FunctionCode &code,FunctionBody &body);
std::vector<const FunctionOp *> prologue_vector_saves(const Image &image,const FunctionCode &code);
struct RestoreRange { std::uint32_t first,last; };
std::optional<std::uint32_t> shared_epilogue(const Image &image,const FunctionCode &code,
                                              std::span<const RestoreRange> restores);
std::string dispatch_update(const Image &image,const FunctionCode &code,const BodyRow &load,const BodyRow &use);
std::string compact_operation(const Image &image,const FunctionCode &code,FunctionBody &body,BodyRow row);
void compact_case_updates(const Image &image,const FunctionCode &code,FunctionBody &body);
void compact_key_chains(const Image &image,const FunctionCode &code,FunctionBody &body);
void order_case_updates(const Image &image,const FunctionCode &code,FunctionBody &body);
std::string full_case_operation(const Image &,const FunctionCode &,FunctionBody &,BodyRow);
void structure_cycles(const Image &image,const FunctionCode &code,FunctionBody &body,bool compact);
// Bias is always relative to the final fixed RSP. Most consumers
// require a frame pointer established after that allocation.
enum class FrameAnchor { AfterAllocation, AnyVerified };
struct Win64PointerFrame {
    std::array<ZydisRegister,8> saved{};
    std::uint32_t body=0,probe_call=0;
    unsigned count=0,bytes=0,bias=0,first_save=UINT32_MAX;
};
// A validated outgoing area alone does not establish a frame pointer
// for interpreting local variables. Zero bytes means no proof.
Image::StackAllocation verified_outgoing_space(const Image &,const FunctionCode &);
// Windowed calls can use a raw prefix when their own graph checks
// every edge into the prologue. Biased frames need a separate proof.
Image::StackAllocation outgoing_prefix(const Image &,std::uint32_t start,std::uint32_t end);
std::optional<Win64PointerFrame> checked_pointer_frame(const Image &,std::uint32_t start,
                                                       std::uint32_t end,const FunctionCode *code=nullptr,
                                                       FrameAnchor anchor=FrameAnchor::AfterAllocation);
// Every unresolved register exit restores a verified Win64 frame.
bool restored_register_exits(const Image &image,const FunctionCode &code);
// A verified teardown also allows nearby physical writes in a point query.
bool restored_caller_writes(const Image &image,const FunctionCode &code);
// Check a GNU cleanup's parent against its own unwind metadata.
bool restored_cleanup_writes(const Image &image,const FunctionCode &code);
bool frame_tail(const Image &image,const FunctionCode &code,std::uint32_t ip,const FunctionOp &op);
bool flags_live_before(const FunctionOp &op);
bool frame_flags_used(const Image &image,const FunctionCode &code,std::uint32_t ip,const FunctionOp &op);
void structure_regions(const Image &image,const FunctionCode &code,FunctionBody &body);
void compact_alternatives(const Image &image,const FunctionCode &code,FunctionBody &body);
void compact_loops(const Image &image,const FunctionCode &code,FunctionBody &body);
bool alignment_before_join(const FunctionCode &code,const BodyRow &row,const BodyRow &next);
void compact_guards(const Image &image,const FunctionCode &code,FunctionBody &body);
void compact_joins(const Image &image,const FunctionCode &code,FunctionBody &body);
void layout_branches(const Image &image,const FunctionCode &code,FunctionBody &body,bool go);
std::string register_choice(const Image &image,const FunctionCode &code,const BodyRow &head,
                            const BodyRow &left,const BodyRow &right,bool taken,const std::string *pair);
std::string branch_expression(const Image &image,const FunctionCode &code,const BodyRow &test,
                              bool taken,const BodyRow *input);
std::optional<unsigned> go_retry_inputs(const Image &image,const FunctionCode &code);
void compact_go_stack(const Image &image,const FunctionCode &code,FunctionBody &body);
void identify_results(const Image &image,const FunctionCode &code,FunctionBody &body,std::uint32_t entry);

// Nodes live as long as their decoded function. Recycle their storage in
// address order on the next query, without maintaining a free list per node.
class InstructionStorage final : public std::pmr::memory_resource {
    static constexpr std::size_t capacity=64u<<10;
    struct alignas(std::max_align_t) Page { std::byte data[capacity]; };
    std::vector<std::unique_ptr<Page>> pages;
    std::size_t used=0,left=0;
    void *next=nullptr;
    void *do_allocate(std::size_t bytes,std::size_t alignment) override {
        if (bytes>capacity || alignment>alignof(Page))
            return std::pmr::new_delete_resource()->allocate(bytes,alignment);
        if (!left || !std::align(alignment,bytes,next,left)) {
            if (used==pages.size()) pages.push_back(std::make_unique_for_overwrite<Page>());
            next=pages[used++]->data;
            left=capacity;
        }
        auto *result=static_cast<std::byte *>(next);
        next=result+bytes;
        left-=bytes;
        return result;
    }
    void do_deallocate(void *p,std::size_t bytes,std::size_t alignment) override {
        if (bytes>capacity || alignment>alignof(Page))
            std::pmr::new_delete_resource()->deallocate(p,bytes,alignment);
    }
    bool do_is_equal(const std::pmr::memory_resource &other) const noexcept override {return this==&other;}
public:
    void rewind() noexcept {used=left=0;next=nullptr;}
    // The eight active slots reuse spare pages. Longer-lived plans keep
    // just the pages backing this function, not an earlier large one.
    std::size_t trim_spare_pages() noexcept {
        while (pages.size()>used) pages.pop_back();
        return used*capacity;
    }
};

// A plan lives only with its owning function, including when first built
// without source-map output. A miss is remembered for subsequent pages.
struct SeriesView {
    bool checked=false;
    std::unique_ptr<NativeAnswer> plan;
    std::size_t storage_bytes() const;
    std::optional<NativeAnswer> page(const Image &,FlowRange,const FunctionCode &,
                                     std::uint32_t limit,std::uint32_t skip,BodyFormat);
    std::optional<NativeAnswer> page(const Image &,FlowRange,const FlowListing &,
                                     std::uint32_t limit,std::uint32_t skip,BodyFormat);
};

// One entry in the per-session cache, bounded by the discovery instruction budget.
struct RecentFunction {
    InstructionStorage pool;
    SeriesView series;
    std::optional<FunctionCode> code;
    std::vector<decltype(FunctionCode::ops)::const_iterator> assembly_checkpoints;
    std::uint32_t entry = 0;
    std::optional<FlowRange> verified_owner;
    std::optional<std::string> leaf;
    std::vector<NativeLine> fields;
    std::vector<NativeLine> compact_fields;
    FloatResult float_result;
    unsigned narrow_result=0;
    bool checked_leaf = false;
    // A mapped request can follow ordinary requests through the C++ API.
    bool mapped_leaf = false;
    std::vector<NativeSourceMap> leaf_sources;
    std::optional<FunctionBody> body;
    // A cleanup call may be queried before planning the normal body.
    // The compact supplement omits bare transfers. IAT calls are selectable
    // by PC but never occupy rows in either normal supplement.
    struct CleanupCalls {
        std::optional<std::vector<NativeLine>> full,compact;
        std::vector<NativeLine> imports;
    };
    CleanupCalls unwind;
    bool matches(std::uint32_t start,std::optional<std::uint32_t> end,bool fragment,NativeMode mode) const {
        if (!code || entry!=start || code->bound!=end || code->fragment!=fragment) return false;
        if (!body || !body->separate_views) return true;
        return mode!=(body->alternatives_checked ? NativeMode::Decompile : NativeMode::Explain);
    }
    void reset(std::uint32_t start) {
        body.reset();
        unwind={};
        series={};
        assembly_checkpoints.clear();
        code.reset();
        pool.rewind();
        code.emplace(&pool);
        entry = start;
        verified_owner.reset();
        checked_leaf = false;
        mapped_leaf = false;
        leaf_sources.clear();
        float_result = {};
        narrow_result=0;
        leaf.reset();
        fields.clear();
        compact_fields.clear();
    }
};
std::vector<NativeLine> switch_outline(const std::map<std::uint32_t,SwitchTable> &tables,bool wide_only,
                                       const std::function<bool(std::uint32_t)> &reached,FlowRange primary={});
struct ExceptionPaths;
std::optional<std::vector<FlowInstruction>> unwind_call_sites(const Image &image,const FlowListing &code,
                                                              FlowRange range,const ExceptionPaths &paths,bool &partial);
NativeAnswer large_cleanup_call(const Image &image,const FlowListing &code,FlowRange range,
                                const ExceptionPaths &paths,std::optional<std::vector<NativeLine>> &cache,
                                std::uint32_t pc,unsigned limit,unsigned skip);
void collect_split_landing_pads(const Image &image,FlowRange range,ExceptionPaths &paths);
// Bounded reachability for independent call setup checks. Verified
// exception roots are entry barriers, never normal predecessor edges.
FlowListing peer_listing(const Image &image,FlowRange range,const ExceptionPaths *cleanups);
// APX never enters the 16-GPR operand map. A checked listing can still
// serve exact machine rows, including the requested CALL and its next page.
NativeAnswer apx_assembly_page(const Image &image,FlowRange range,unsigned limit,unsigned skip,
                               BodyFormat format,const FlowListing *listing=nullptr);
bool listed_call(const Image &image,const FlowInstruction &item,BodyFormat format,const TransferNotes *transfers);
// Borrowed only for this decode. Only the parent RVA enters the cache key.
struct SelectedArm {
    const FlowListing *listing=nullptr;
    std::uint32_t owner=UINT32_MAX;
};
NativeAnswer explain_function(const Image &image, std::uint32_t start, std::optional<std::uint32_t> end,
                              NativeMode mode, std::uint32_t limit, std::uint32_t skip, RecentFunction *recent = nullptr,
                              bool fragment = false, bool *large = nullptr,BodyFormat format={},
                              const FlowListing *listing=nullptr,FieldCache *cache=nullptr,
                              const ExceptionPaths *exception_paths=nullptr,SelectedArm arm={},
                              discovery::LayoutEvidence *evidence=nullptr);

// A transient view used while preparing a decoded window. Its source
// index belongs to the listing and is also used by direct call queries.
struct CallWindow {
    const FlowListing &listing;
    struct CallPredecessors &sources;
};

// Each function keeps its row offsets. All large functions in the session
// share the heavier decoded windows, including their reusable operand pools.
struct LargeBodyPages {
    struct Offsets {
        std::vector<std::array<std::size_t,2>> rows;
        SeriesView series;
    };
    struct Window {
        RecentFunction function;
        FlowRange range{};
        std::size_t index = SIZE_MAX;
    };
    std::list<Window> recent;
    NativeAnswer page(const Image &image, FlowRange range, Offsets &offsets, const CallWindow &view,
                      NativeMode mode, std::uint32_t limit, std::uint32_t skip,BodyFormat format={},
                      unsigned outline_count=0,bool local_writes=false,bool anchor_probe=false);
};
} // namespace dfa::native
