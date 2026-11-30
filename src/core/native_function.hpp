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
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    std::optional<std::uint32_t> direct;
};

struct FunctionCode {
    explicit FunctionCode(std::pmr::memory_resource *storage) : ops(storage) {}
    std::pmr::map<std::uint32_t, FunctionOp> ops;
    std::set<std::uint32_t> labels;
    std::string partial;
    bool inferred = false;
};

std::string hex_rva(std::uint64_t value);
std::string format_flow_instruction(const Image &image, std::uint32_t rva, unsigned length,
                                    std::optional<std::uint32_t> direct);
std::optional<std::string> comparison_condition(ZydisMnemonic operation, ZydisMnemonic branch, unsigned bits,
                                                std::string left, std::string right);
std::optional<std::string> leaf_return(const FunctionCode &code, std::uint32_t entry);
// One entry in the per-session cache, bounded by the discovery instruction budget.
struct RecentFunction {
    std::pmr::unsynchronized_pool_resource pool;
    std::optional<FunctionCode> code;
    std::vector<decltype(FunctionCode::ops)::const_iterator> assembly_checkpoints;
    std::uint32_t entry = 0;
    std::vector<NativeLine> pseudo;
    std::string pseudo_scope;
    std::set<std::uint32_t> heads;
    std::vector<NativeLine> explanation;
    std::string explain_scope;
    bool explain_asm = false;
    void reset(std::uint32_t start) {
        assembly_checkpoints.clear();
        code.reset();
        pool.release();
        code.emplace(&pool);
        entry = start;
        explain_asm = false;
        pseudo.clear();
        pseudo_scope.clear();
        heads.clear();
        explanation.clear();
        explain_scope.clear();
    }
};
NativeAnswer explain_function(const Image &image, std::uint32_t start, std::optional<std::uint32_t> end,
                              NativeMode mode, std::uint32_t limit, std::uint32_t skip, RecentFunction *recent = nullptr);
} // namespace dfa::native
