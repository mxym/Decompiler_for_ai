#pragma once
#include "native_decode.hpp"
#include <array>
#include <optional>
#include <string_view>

namespace dfa::native {
// Four bits describe the four 32-bit lanes in the low 128 bits of a vector.
struct XmmPart {
    unsigned id, lanes;
};
std::optional<XmmPart> xmm_query(std::string_view name);
int xmm_id(ZydisRegister reg);
std::string xmm_part(XmmPart part);
struct XmmWrite {
    unsigned affected=0, zero=0;
    std::array<unsigned,ZYDIS_MAX_OPERAND_COUNT_VISIBLE> inputs{};
    bool known=false, masked=false;
};
XmmWrite xmm_write(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops,unsigned lanes);
XmmWrite xmm_origin_lane_select(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops,unsigned lanes);
unsigned xmm_use_lanes(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops,unsigned id);
bool xmm_store_copy(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops);
bool xmm_full_copy(const ZydisDecodedInstruction &ins);
bool xmm_accumulates(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops);
}
