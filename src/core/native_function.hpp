#pragma once

#include "native_image.hpp"
#include "dfa/native_query.hpp"
extern "C" {
#include "Zydis.h"
}
#include <map>
#include <memory_resource>
#include <set>

namespace dfa::native {
struct FunctionOp {
    // Zydis initializes the instruction and every decoded visible operand.
    // Avoid zeroing all unused operand slots on each map insertion.
    FunctionOp() noexcept {}
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    std::optional<std::uint32_t> direct;
    ZyanU32 live_flags_after = 0;
};

struct FunctionCode {
    explicit FunctionCode(std::pmr::memory_resource *storage) : ops(storage) {}
    std::pmr::map<std::uint32_t, FunctionOp> ops;
    std::set<std::uint32_t> labels;
    std::string partial;
    std::optional<std::uint32_t> bound, resume_rva;
    bool inferred = false;
    bool fragment = false;
};

std::string hex_rva(std::uint64_t value);
std::string format_flow_instruction(const Image &image, std::uint32_t rva, unsigned length,
                                    std::optional<std::uint32_t> direct);
std::optional<std::string> comparison_condition(ZydisMnemonic operation, ZydisMnemonic branch, unsigned bits,
                                                std::string left, std::string right);
std::optional<std::string> leaf_return(const FunctionCode &code, std::uint32_t entry);
// Rows refer to decoded instructions owned by this function's arena.
enum class BodyRowKind { Text, Statement, Assembly, ShortAssembly, Update };
struct BodyRow {
    std::uint32_t rva;
    BodyRowKind kind;
    const FunctionOp *op;
    std::string text;
};
struct FunctionBody {
    std::vector<BodyRow> rows;
    std::size_t assembly_anchor_cost = 0;
    bool inline_assembly = false;
    bool has_short_assembly = false;
    std::optional<bool> prefer_assembly;
};

// One entry in the per-session cache, bounded by the discovery instruction budget.
struct RecentFunction {
    std::pmr::unsynchronized_pool_resource pool;
    std::optional<FunctionCode> code;
    std::vector<decltype(FunctionCode::ops)::const_iterator> assembly_checkpoints;
    std::uint32_t entry = 0;
    std::optional<std::string> leaf;
    bool checked_leaf = false;
    std::optional<FunctionBody> body;
    void reset(std::uint32_t start) {
        body.reset();
        assembly_checkpoints.clear();
        code.reset();
        // Reuse these fixed-size nodes on the next function in this session slot.
        code.emplace(&pool);
        entry = start;
        checked_leaf = false;
        leaf.reset();
    }
};
NativeAnswer explain_function(const Image &image, std::uint32_t start, std::optional<std::uint32_t> end,
                              NativeMode mode, std::uint32_t limit, std::uint32_t skip, RecentFunction *recent = nullptr,
                              bool fragment = false);
} // namespace dfa::native
