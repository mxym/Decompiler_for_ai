#pragma once
#include "native_decode.hpp"
#include "native_xref_indirect.hpp"
#include "native_xref_scratch.hpp"
#include "native_xref_visited.hpp"
#include <compare>
#include <functional>
#include <future>
#include <memory>

namespace dfa::native { struct CallCases; }
namespace dfa::native::xref {
struct ReturnedPointer;
struct StoreDefinition;
// Shared only by the transfer sites of one immutable local graph. Cache
// instruction facts, never the caller's path, live flags or target decision.
struct TransferDecode {
    struct Written {
        std::uint32_t possible,first_page,last_page;
        bool complete,ready=false;
    };
    struct Data {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT];
        std::uint32_t ip;
        mutable Written written;
    };
    // A single-pass projection never pays for a page of decoded rows.
    static const Data *once(std::span<const std::uint8_t> bytes,Data &scratch) {
        return intel_decoder().read_data_selected(bytes,scratch.ins,scratch.ops) ? &scratch : nullptr;
    }
    const Data *read(std::uint32_t ip,std::span<const std::uint8_t> bytes,Data &scratch);
    // Call only between independent outer walks. A nested proof may
    // still be holding a reference to an earlier decoded instruction.
    void next_site();
private:
    friend struct TransferPaths;
    struct Straight {
        std::uint32_t ip;
        std::uint16_t unchanged;
        std::uint8_t length;
        bool store:1;
        bool initial_blocked:1;
    };
    struct Guard {
        std::uint32_t ip,first_page,last_page;
        bool taken,possible,complete,ready;
    };
    // Instruction and edge facts live only until the graph gains another
    // entry. No caller-specific register values or memory contents.
    struct Reuse {
        std::array<Straight,4096> steps{};
        std::array<Guard,1024> guards{};
    };
    std::unique_ptr<Reuse> reuse;
    static constexpr unsigned capacity=4096,block=32;
    struct Index {
        std::array<std::uint16_t,2*capacity> tags{};
        std::array<std::unique_ptr<Data[]>,capacity/block> pages;
        unsigned count=0;
    };
    unsigned cold=32;
    std::unique_ptr<Index> index;
};
struct PointerSource {
    int reg=-1;
    bool stack=false, low=false;
    std::int64_t offset=0;
    bool table=false;
    static PointerSource global(std::uint32_t slot) { return {-1,false,false,slot}; }
    bool operator==(const PointerSource &) const = default;
};
struct TransferBudget {
    // Decoded predecessors in one local register-to-frame projection.
    static constexpr unsigned frame_copy_instructions=16;
    // Total predecessor decodes for alias checks per transfer. An
    // exhausted check leaves the intervening write as a possible alias.
    static constexpr unsigned frame_alias_instructions=6*frame_copy_instructions;
    // Larger adjustments do not establish an ordinary frame-relative address.
    static constexpr int fixed_frame_delta=1<<20;
    // Number of dependent qword reads in the compact pointer expression.
    // A fifth read exceeds the representation and leaves the transfer open.
    static constexpr unsigned pointer_reads=4;
    // Predecessor states, including split paths and retained loop states.
    static constexpr unsigned pointer_states=2048;
    // Number of separately audited read-only callees for one transfer.
    static constexpr unsigned saved_slot_leaf_calls=2;
};
struct InitialPointerPath {
    std::array<std::int64_t,TransferBudget::pointer_reads> offsets{};
    std::uint32_t root=0,load=0;
    unsigned count=0;
};
// Extra evidence is local to a displayed transfer. Never publish a candidate
// based on an object type or a mutable initializer as an unconditional edge.
struct DispatchInput {
    int receiver=-1;
    std::int64_t adjustment=0,slot=0;
    std::uint32_t global=0,excluded=0,relative=0;
    int index=-1;
    bool compared=false,abi_exclusion=false;
    std::uint32_t getter=0,constructor=0,load=0;
    std::uint32_t getter_call=0,getter_entry=0;
    bool getter_limited=false;
    bool conditional_base=false;
    std::uint64_t guarded_indices=0,abi_indices=0;
    std::uint32_t site=0,instance=0;
    bool nested=false,loop_base=false,spill=false;
    std::array<std::uint16_t,3> descriptor{};
    std::uint32_t guard=0,equal_arm=0;
    // Local preview only. No graph walker may use these as successors.
    std::uint32_t abi_byte_table=0;
    // Every ABI-only row aliases a destination already proved by a
    // different path. No additional edge may be published from this.
    bool same_local_targets=false;
    // A GOT comparison excludes the local implementation only under
    // the same binding hypothesis as the corresponding virtual slot.
    bool local_comparison=false;
    std::int32_t virtual_slot=0; // signed byte displacement from a proven vptr or vbptr
    InitialPointerPath initial{};
};
struct TransferTargets {
    std::vector<std::uint32_t> values;
    // Import slot RVAs denote external symbols. Never visit them as code.
    std::vector<std::uint32_t> imports;
    std::optional<std::int64_t> stack_base;
    bool complete=true;
    std::optional<std::uint32_t> byte_table;
    std::string first_if;
    std::vector<std::pair<std::uint32_t,std::uint32_t>> selected;
    std::uint32_t first_page=UINT32_MAX,last_page=0;
    void depends_on(std::uint32_t ip) {
        first_page=std::min(first_page,ip>>16);
        last_page=std::max(last_page,ip>>16);
    }
};

// Display witnesses for a code pointer actually read from a fixed image
// address. Do not use the table base as an additional transfer target.
struct FixedTransferSlot {
    std::uint32_t base=0,slot=0,target=0;
    auto operator<=>(const FixedTransferSlot &) const = default;
};
enum class CallbackView : std::uint8_t { Targets, Tables };

// The whole-image index and a local function graph supply the same three
// facts to the transfer proof without allocating each other's indexes.
struct TransferPaths {
    using Previous=std::function<unsigned(std::uint32_t)>;
    using Visit=std::function<void(std::uint32_t)>;
    Previous previous;
    std::function<bool(std::uint32_t)> root;
    std::function<bool(std::uint32_t,const Visit &)> predecessors;
    // A local graph may establish immutable argument copies for the
    // duration of the function body. Indexed by the destination GPR.
    struct SavedInput {std::uint32_t from=0; int reg=-1;};
    std::array<SavedInput,16> saved_inputs{};
    // Only the on-demand closure record query can assume Win64 preserved
    // registers and ask for an argument's stack base. Never set for xrefs.
    bool capture_record=false;
    TransferDecode *decoded=nullptr;
    bool edges_only=false;
    std::uint32_t revision=0;
    // The global walk can also see incoming edges from other
    // functions. A local graph already carries its independent roots.
    std::function<bool(std::uint32_t,std::uint32_t,std::uint32_t)> enters;
    // Require a unique decoded predecessor. A root or incomplete
    // predecessor list fails unless one_path explicitly permits a
    // partial answer. Use taken to distinguish an edge from previous().
    bool incoming(const Image &image,std::uint32_t &ip,bool &taken,ZydisDecodedInstruction &ins,
                  ZydisDecodedOperand *ops,TransferTargets &out,bool one_path=false) const;
    bool threaded_table(const Image &,FilePointers &,std::uint32_t site,
                        const ZydisDecodedOperand &,TransferTargets &,DispatchInput *) const;
    // A literal on even one incoming path is reason to defer to the
    // ordinary transfer resolver, before inferring a table from storage.
    static bool literal_index(const Image &image,std::span<const std::uint32_t> sequence,ZydisRegister index);
    // A spill can remain as a conditional observation, never an edge.
    bool follow_saved_slot(const Image &,std::uint32_t ip,const ZydisDecodedInstruction &call,
                           unsigned offset,unsigned &work,bool &conditional) const;
    // Display-only check for earlier overlapping writes. A root can
    // arrive with any value, so this never proves an initializer stable.
    bool permits_initial_pointer(const Image &,FilePointers &,std::uint32_t slot,std::uint32_t before) const;
    // Resolve one complete reaching write at the publication point.
    // The result can name code or data, including a virtual zero-fill object.
    std::optional<std::uint32_t> installed_pointer(const Image &,FilePointers &,std::uint32_t slot,
                                                   std::uint32_t before) const;
    TransferTargets resolve(const Image &image,FilePointers &slots,std::uint32_t site,PointerSource input,
                            std::string *origin=nullptr,std::uint32_t entry=UINT32_MAX,DispatchInput *dispatch=nullptr,
                            const ReturnedPointer *expression=nullptr,bool group_offsets=true,
                            std::span<FixedTransferSlot> fixed={},bool extended_stack=true,bool observe_getter=false) const;
    // The same unique-predecessor scalar proof used for argument selectors.
    std::optional<std::uint64_t> exact_register(const Image &,std::uint32_t site,unsigned reg) const;
    std::uint64_t successor_rows(const Image &image,std::uint32_t entry,std::uint32_t load,
                                 std::uint32_t base,ZydisRegister table,ZydisRegister selector) const;
    std::string callback(const Image &image,FilePointers &slots,std::uint32_t site,bool conditional_only=false,
                         CallCases *cases=nullptr,bool terminal=false,CallbackView view=CallbackView::Targets) const;
private:
    std::optional<ZydisDecodedOperand> outgoing_store(const Image &image,std::uint32_t &site,
        std::int64_t offset,unsigned width,TransferTargets &out) const;
    std::string guarded_callback(const Image &image,FilePointers &slots,std::uint32_t site,const ReturnedPointer &selector,
                                 std::uint32_t base,std::uint32_t jump,CallCases *cases) const;
    std::optional<std::uint64_t> argument(const Image &image,std::uint32_t site,const ReturnedPointer &base,unsigned width,
                                          TransferTargets &out) const;
    template<class Point,class Step,class Miss,class Fast=std::nullptr_t>
    void proof_inputs(const Image &,const Point &,TransferTargets &,unsigned *guards,
                      Step step,Miss miss,Fast fast=nullptr,bool *unique=nullptr) const;
    template<class Edge>
    bool paths_to(const Image &image,std::uint32_t ip,TransferTargets &out,unsigned &fuel,Edge &&visit) const;
    std::array<std::int64_t,16> stack_inputs(const Image &image,std::uint32_t ip,TransferTargets &out,
                                             unsigned *work=nullptr,bool *escaped=nullptr,int anchor=4) const;
    bool same_receiver(const Image &image,std::uint32_t ip,ZydisRegister saved,TransferTargets &out) const;
    bool stores(const Image &image,FilePointers &slots,std::uint32_t slot,std::uint32_t ip,std::uint32_t flags,
                TransferTargets &out,std::vector<StoreDefinition> &definitions,bool *initial_blocked=nullptr) const;
    void compared_target(const Image &image,std::uint32_t site,int reg,TransferTargets &out,DispatchInput *info) const;
    struct TableInputs {
        std::vector<std::pair<std::uint64_t,std::uint64_t>> pairs;
        // Per-base bit sets for guarded paths, separate from exact
        // literals. Validate the entire set before publishing a transfer.
        std::vector<std::pair<std::uint64_t,std::uint64_t>> ranges;
        std::optional<std::uint64_t> base;
        bool closed=true,base_known=true,distinct=false,abi_covered=false;
        std::uint64_t guarded_indices=0,abi_indices=0;
    };
    TableInputs table_inputs(const Image &image,std::uint32_t ip,ZydisRegister address,ZydisRegister index,
                                   TransferTargets &out,bool local,std::uint32_t arm=UINT32_MAX,
                                   std::uint32_t arm_base=0,unsigned limit=8192) const;
    bool pointer_table(const Image &image,FilePointers &slots,std::uint32_t ip,const ZydisDecodedOperand &memory,
                       TransferTargets &out,decltype(TransferTargets::selected) *ranges) const;
    std::uint32_t flag_states(const Image &image,std::uint32_t ip,std::uint32_t predicate,TransferTargets &out) const;
    std::uint32_t written_flags(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &ins,
                                const ZydisDecodedOperand *operands,ZyanU32 live,TransferTargets &out) const;
    std::optional<std::uint64_t> constant(const Image &image,std::uint32_t ip,const ZydisDecodedOperand &operand,
                                          TransferTargets &out,std::uint64_t *possible_bits=nullptr) const;
};

// Only explicit branches need reverse records. Fall-through is read from the
// instruction-start bitmap; function/call entries also admit an unknown input.
class TransferFlow {
public:
    TransferFlow(std::size_t ranges,InstructionStarts &entries) : roots(ranges), entries(entries), pages(ranges) {}
    void root(std::uint32_t ip) {
        if (version==1) roots.mark(ip);
        else if (!(roots.word(ip)&(UINT64_C(1)<<(ip%64)))) { roots.mark(ip); touch(ip); }
    }
    void touch(std::uint32_t ip) { pages[ip>>16].version=version; }
    bool changed(std::uint32_t first,std::uint32_t last,std::uint32_t since) const {
        if (!since) return true;
        for (auto i=first;i<=last;++i) if (pages[i].version>since) return true;
        return false;
    }
    std::uint32_t version=1;
    bool available();
    bool prepare_readers();
    void branch(std::uint32_t source,std::uint32_t target);
    bool single_entry_switch(const Image &image,InstructionStarts &visited,std::uint32_t first,std::uint32_t end,
                             std::uint32_t jump,std::span<const std::uint8_t> verified={});
    TransferTargets resolve(const Image &image,FilePointers &slots,std::uint32_t ip,PointerSource input,
                            const std::function<unsigned(std::uint32_t)> &previous);
private:
    InstructionStarts roots;
    InstructionStarts &entries;
    struct Page { std::vector<std::uint64_t> edges; std::uint32_t version=1; bool sorted=true; };
    std::vector<Page> pages;
    struct Run { ScratchMapping mapping; std::vector<std::uint32_t> offsets; };
    std::vector<Run> runs;
    std::size_t count=0;
    bool storage_failed=false;
    std::future<std::optional<Run>> packing;
    static std::optional<Run> pack(std::vector<Page> pages);
    bool spill();
    bool predecessors(std::uint32_t ip,const std::function<void(std::uint32_t)> &visit,unsigned limit=64);
};
} // namespace dfa::native::xref
