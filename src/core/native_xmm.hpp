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
void xmm_copy_mask(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops,
                   std::uint64_t mask,XmmWrite &write);
unsigned xmm_use_lanes(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops,unsigned id);
bool xmm_constant_mask(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops);
// XMM4 and XMM5 are volatile temporaries in Win64 but argument
// registers under vectorcall. Keep one bit per byte so an implicit
// merge by PINSRW is distinct from a later read of a stale word.
struct WinVectorInputs {
    std::array<std::uint16_t,32> bytes{};
    std::uint32_t active=0;
    explicit operator bool() const { return active!=0; }
    bool operator==(const WinVectorInputs &) const=default;
    static WinVectorInputs entry() {
        WinVectorInputs r;
        r.set(4,65535);
        r.set(5,65535);
        return r;
    }
    void set(unsigned id,unsigned value) {
        bytes[id]=static_cast<std::uint16_t>(value);
        if (bytes[id]) active|=1u<<id;
        else active&=~(1u<<id);
    }
    void join(const WinVectorInputs &other);
    bool covers(const WinVectorInputs &other) const;
    bool transferred() const { return (active&~0x30u)!=0; }
    bool returned() const { return bytes[0]!=0; }
    WinVectorInputs retained(unsigned mask) const {
        WinVectorInputs r;
        if (mask&16) r.set(4,bytes[4]);
        if (mask&32) r.set(5,bytes[5]);
        return r;
    }
};
bool win64_extended_xmm_read(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops,
                             WinVectorInputs &live);
// Width of the scalar result before upper-lane clearing or merging.
unsigned xmm_scalar_result_bits(const ZydisDecodedInstruction &ins);
// Numeric scalar input, excluding bit copies and integer sources.
unsigned xmm_numeric_source_bits(const ZydisDecodedInstruction &ins);
// Scalar arithmetic conversion between the integer and SSE banks.
bool xmm_integer_conversion(const ZydisDecodedInstruction &ins);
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
