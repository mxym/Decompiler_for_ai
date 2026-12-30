#pragma once
#include "native_decode.hpp"
#include <array>

namespace dfa::native {
struct FunctionCode;
struct FunctionOp;

// One active bit per physical register. Each consumer requests a
// hardware slice in bits (GPR), bytes (ABI) or dword lanes (vector).
template<class Mask,unsigned Count=32> struct RegisterSet {
    static_assert(Count>=16 && Count<=32);
    std::array<Mask,Count> parts{};
    std::uint32_t active=0;
    bool operator==(const RegisterSet &) const=default;
    explicit operator bool() const { return active!=0; }
    Mask operator[](unsigned id) const { return parts[id]; }
    void set(unsigned id,std::uint64_t value) {
        parts[id]=static_cast<Mask>(value);
        if (parts[id]) active|=1u<<id;
        else active&=~(1u<<id);
    }
    void need(unsigned id,std::uint64_t mask) { set(id,parts[id]|mask); }
    void consume(unsigned id,std::uint64_t mask) { set(id,parts[id]&~mask); }
    void clear_low() {
        for (unsigned i=0;i<16;++i) parts[i]=0;
        active&=0xffff0000u;
    }
};

// GPR masks are physical bits in the enclosing register, including the
// high half cleared by a 32-bit write. Low vector masks are four lanes
// of 32 bits each. "written" includes conditional changes. "replaced"
// contains only the portions that cannot retain their old value.
struct MicroAccess {
    std::uint64_t read=0,written=0,replaced=0,zero=0;
    unsigned operand=UINT32_MAX;
    bool implicit=false;
};
struct MicroFlags {
    std::uint32_t read=0,written=0,replaced=0,undefined=0,zero=0,one=0;
};
struct MicroRegisters {
    std::uint32_t read=0,written=0,wide=0;
};
struct MicroVectors {
    std::uint32_t written=0,primary=UINT32_MAX;
};
struct MicroMemory {
    bool reads=false,writes=false,conditional=false;
};
struct MicroInstruction {
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand op[ZYDIS_MAX_OPERAND_COUNT];
    void assign(const MicroInstruction &source);
};

namespace micro {
inline bool shift_or_rotate(ZydisMnemonic m) {
    return m==ZYDIS_MNEMONIC_SHL || m==ZYDIS_MNEMONIC_SHR || m==ZYDIS_MNEMONIC_SAR ||
           m==ZYDIS_MNEMONIC_ROL || m==ZYDIS_MNEMONIC_ROR;
}
inline bool carry_rotate(ZydisMnemonic m) { return m==ZYDIS_MNEMONIC_RCL || m==ZYDIS_MNEMONIC_RCR; }
inline bool funnel_shift(ZydisMnemonic m) { return m==ZYDIS_MNEMONIC_SHLD || m==ZYDIS_MNEMONIC_SHRD; }
struct ShiftCount {
    unsigned masked=0,effective=0;
    bool immediate=false;
};
enum class ShiftWrite { Written, Possible, Unchanged };
ShiftCount shift_count(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops);
ShiftWrite shift_write(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops);
inline ShiftCount shift_count(const MicroInstruction &op) { return shift_count(op.ins,op.op); }
inline ShiftWrite shift_write(const MicroInstruction &op) { return shift_write(op.ins,op.op); }
bool opaque(const ZydisDecodedInstruction &ins);
} // namespace micro

// A visible-only view borrows the frozen FunctionOp. When hidden data
// operands or a bare IP are needed, the returned view pins the selected
// decode so recursive reads and eviction do not invalidate its operands.
struct MicroOp {
    const ZydisDecodedInstruction *ins=nullptr;
    std::span<const ZydisDecodedOperand> operands;
    std::shared_ptr<const MicroInstruction> decoded;
    explicit operator bool() const { return ins!=nullptr; }
    MicroAccess gpr(unsigned id) const;
    MicroAccess low_vector(unsigned id) const;
    MicroRegisters gprs() const;
    MicroVectors vectors() const;
    MicroMemory memory() const;
    MicroFlags flags() const;
};
inline MicroOp micro_op(const MicroInstruction &row) {
    return {&row.ins,std::span(row.op).first(row.ins.operand_count),{}};
}

struct MicroIR {
    MicroIR()=default;
    MicroIR(const MicroIR &)=delete;
    MicroIR &operator=(const MicroIR &)=delete;
    // A request costs the caller one instruction, whether cached or not.
    // Passing a nonzero length verifies a frozen CFG boundary.
    MicroOp read(const Image &image,std::uint32_t ip,unsigned length=0) const;
    std::size_t storage_bytes() const;
private:
    // Allocate and retire records in small groups. A borrowed MicroOp
    // pins the group and can outlive both eviction and the whole graph.
    struct Entry {
        Entry *next;
        std::uint32_t ip,page;
        MicroInstruction record;
    };
    struct Page {
        unsigned used=0;
        std::array<Entry,8> rows;
    };
    mutable std::array<Entry *,128> heads{};
    mutable std::array<std::shared_ptr<Page>,32> pages;
    mutable std::uint32_t hand=0,reused=0;
    Entry *&bucket(std::uint32_t ip) const { return heads[(ip*0x9e3779b9u)>>25]; }
    Entry *fill(const Image &,std::uint32_t ip,unsigned length) const;
};

// Physical effects only. A call's ABI clobbers require a separate,
// independently proved callee/ABI summary.
MicroOp micro_op(const Image &image,const FunctionCode &code,std::uint32_t ip,const FunctionOp &op);
} // namespace dfa::native
