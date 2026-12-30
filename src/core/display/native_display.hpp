#pragma once

#include <cstdint>
#include <functional>
#include <string>

extern "C" {
#include "Zydis.h"
}

namespace dfa::native {
struct FunctionOp;
struct Image;

namespace display {
std::string hex_offset(std::int64_t displacement,bool have_base=true);
std::string unsigned_hex(std::uint64_t value,unsigned bits);
std::string immediate(const FunctionOp &op,const ZydisDecodedOperand &value);
bool liftable_scalar(const FunctionOp &op);
std::string scalar_statement(const FunctionOp &op,bool compact,const std::function<std::string(unsigned)> &operand);
bool pure_register_self_move(const FunctionOp &op);
bool memory_copy_to_self(const FunctionOp &load,const FunctionOp &store);
std::string operand_preview(const Image &image,std::uint32_t ip,const FunctionOp &op);
}
}
