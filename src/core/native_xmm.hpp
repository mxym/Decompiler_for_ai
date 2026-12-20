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
unsigned xmm_use_lanes(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops,unsigned id);
// Width of the scalar result before upper-lane clearing or merging.
unsigned xmm_scalar_result_bits(const ZydisDecodedInstruction &ins);
// Numeric scalar input, excluding bit copies and integer sources.
unsigned xmm_numeric_source_bits(const ZydisDecodedInstruction &ins);
// Width of an element of a lane-wise packed floating operation.
unsigned xmm_packed_float_bits(const ZydisDecodedInstruction &ins);
// A scalar consumer can give a bit copy its interpretation. When the
// consumer is also a bit copy, require an actual floating producer.
bool xmm_argument_write(const ZydisDecodedInstruction &ins,const XmmWrite &effect,
                        unsigned bits,bool require_type);
bool xmm_store_copy(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops);
bool xmm_load_copy(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops);
bool xmm_full_copy(const ZydisDecodedInstruction &ins);
// Propagate one operand of a lane-wise copy, mask, or shuffle. Each
// byte names a source set in bits 0..3. Bits 4 and 5 retain a low
// float or double selected by a floating shuffle or unpack. Bit 6
// marks an unverified upper arithmetic result. Bit 7 blocks moved
// and unverified lanes from proving an ordinary scalar input.
std::optional<unsigned> xmm_lane_transfer(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops,
                                          unsigned operand,unsigned sources);
bool xmm_accumulates(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops);
}
