#pragma once
#include <algorithm>
#include <array>
#include <string>
#include <string_view>
#include <cstdint>
#include <span>
#include <memory>
#include <optional>
#include <new>
extern "C" {
#include "dfa_visible.h"
}

namespace dfa::native {
struct Image;
// A 32-bit GPR definition clears the upper half. A narrower write
// cannot define the whole register for callers of this helper.
inline std::optional<std::uint64_t> direct_gpr_literal(
    const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v) {
    if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || (ins.attributes&ZYDIS_ATTRIB_HAS_LOCK) ||
        ins.operand_count_visible!=2 || v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        (v[0].size!=32 && v[0].size!=64)) return {};
    if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
        return v[0].size==32 ? std::uint32_t(v[1].imm.value.u) : v[1].imm.value.u;
    if ((ins.mnemonic==ZYDIS_MNEMONIC_XOR || ins.mnemonic==ZYDIS_MNEMONIC_SUB) &&
        v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].reg.value==v[0].reg.value) return 0;
    return {};
}
// The same register is inspected at every step of several backwards
// walks. Normalize its physical id once, including high-byte aliases.
// The operand still supplies the exact width and byte position.
inline int gpr_number(ZydisRegister r) {
    static constexpr auto numbers=[] {
        std::array<std::int8_t,ZYDIS_REGISTER_R15+1> ids;
        ids.fill(-1);
        for (int i=0;i<16;++i) {
            if (i<4) ids[ZYDIS_REGISTER_AL+i]=static_cast<std::int8_t>(i);
            // AH..BH alias AL..BL, then SPL..R15B continue with index 4.
            ids[ZYDIS_REGISTER_AH+i]=static_cast<std::int8_t>(i);
            ids[ZYDIS_REGISTER_AX+i]=ids[ZYDIS_REGISTER_EAX+i]=ids[ZYDIS_REGISTER_RAX+i]=static_cast<std::int8_t>(i);
        }
        return ids;
    }();
    return static_cast<unsigned>(r)<numbers.size() ? numbers[r] : -1;
}
inline ZydisRegister enclosing64(ZydisRegister r) {
    const auto id=gpr_number(r);
    return id>=0 ? static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+id) :
        r==ZYDIS_REGISTER_NONE ? r : ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r);
}
// The visible operands completely describe data dependencies for these
// forms. Hidden flags and IP are handled separately by the flow analysis.
// Keep LOOP, JCXZ, string ops, implicit multiply/divide and CL shifts on
// the full path. In particular, IMUL r/m has two implicit GPRs.
inline bool visible_data(const ZydisDecodedInstruction &ins) { return ZydisDfaVisibleData(&ins); }
// State restores can replace XMM registers without an explicit operand
// for any of them. An unknown XRSTOR feature mask can include SSE.
inline bool restores_vector_state(ZydisMnemonic m) {
    return m==ZYDIS_MNEMONIC_FXRSTOR || m==ZYDIS_MNEMONIC_FXRSTOR64 ||
           m==ZYDIS_MNEMONIC_XRSTOR || m==ZYDIS_MNEMONIC_XRSTOR64 ||
           m==ZYDIS_MNEMONIC_XRSTORS || m==ZYDIS_MNEMONIC_XRSTORS64;
}
// Some memory-shaped operands encode padding or a cache-line hint. They
// cannot establish a data load, a store, or the size of a record member.
inline bool address_hint(const ZydisDecodedInstruction &ins) {
    return ins.mnemonic==ZYDIS_MNEMONIC_NOP || ins.meta.category==ZYDIS_CATEGORY_PREFETCH ||
           ins.meta.category==ZYDIS_CATEGORY_PREFETCHWT1 || ins.mnemonic==ZYDIS_MNEMONIC_CLDEMOTE ||
           ins.mnemonic==ZYDIS_MNEMONIC_CLFLUSH || ins.mnemonic==ZYDIS_MNEMONIC_CLFLUSHOPT ||
           ins.mnemonic==ZYDIS_MNEMONIC_CLWB || ins.mnemonic==ZYDIS_MNEMONIC_INVLPG;
}
inline bool bit_string_index(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
    return (ins.mnemonic==ZYDIS_MNEMONIC_BT || ins.mnemonic==ZYDIS_MNEMONIC_BTS ||
            ins.mnemonic==ZYDIS_MNEMONIC_BTR || ins.mnemonic==ZYDIS_MNEMONIC_BTC) &&
           ins.operand_count_visible==2 && ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER;
}
// ABI fallback requires a separately established function boundary.
bool direct_call_preserves(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &call,ZydisRegister reg,
                           bool allow_abi=false);
// No writes on any reachable path. GPRs in low bits, XMM0..15 in high bits.
unsigned direct_leaf_untouched(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &call,
                               unsigned *unused_vectors=nullptr);
// A restored tail can leave the current graph through a Win64 leaf
// without an unwind row. Check all reachable paths, including loops.
bool win64_leaf_exit(const Image &image,std::uint32_t entry);
// Same write check with one extra level of direct helpers and local switches.
unsigned direct_selector_untouched(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &call);
// A Win64 leaf whose stores cannot reach private caller slots above shadow space.
bool win64_private_inputs_safe(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &call);
// A leaf that defines RAX once without changing any input registers.
std::optional<std::uint32_t> direct_pointer_getter(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &call,
                                                   ZydisDecodedInstruction &definition,ZydisDecodedOperand &value);
struct AccumulatorExtension {
    ZydisRegister source = ZYDIS_REGISTER_NONE, destination = ZYDIS_REGISTER_NONE;
    bool high = false;
};
inline AccumulatorExtension accumulator_extension(ZydisMnemonic m) {
    switch (m) {
    case ZYDIS_MNEMONIC_CBW:  return {ZYDIS_REGISTER_AL, ZYDIS_REGISTER_AX};
    case ZYDIS_MNEMONIC_CWDE: return {ZYDIS_REGISTER_AX, ZYDIS_REGISTER_EAX};
    case ZYDIS_MNEMONIC_CDQE: return {ZYDIS_REGISTER_EAX, ZYDIS_REGISTER_RAX};
    case ZYDIS_MNEMONIC_CWD:  return {ZYDIS_REGISTER_AX, ZYDIS_REGISTER_DX, true};
    case ZYDIS_MNEMONIC_CDQ:  return {ZYDIS_REGISTER_EAX, ZYDIS_REGISTER_EDX, true};
    case ZYDIS_MNEMONIC_CQO:  return {ZYDIS_REGISTER_RAX, ZYDIS_REGISTER_RDX, true};
    default: return {};
    }
}
inline bool implicit_integer_math(const ZydisDecodedInstruction &ins) {
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_IDIV: case ZYDIS_MNEMONIC_DIV: case ZYDIS_MNEMONIC_MUL: case ZYDIS_MNEMONIC_MULX: return true;
    case ZYDIS_MNEMONIC_IMUL: return ins.operand_count_visible == 1;
    default: return false;
    }
}
inline bool frame_slot(const ZydisDecodedOperand &op,unsigned address_width) {
    return address_width==64 && op.type==ZYDIS_OPERAND_TYPE_MEMORY && op.mem.type==ZYDIS_MEMOP_TYPE_MEM &&
           (op.mem.base==ZYDIS_REGISTER_RSP || op.mem.base==ZYDIS_REGISTER_RBP) &&
           op.mem.index==ZYDIS_REGISTER_NONE && op.mem.segment==ZYDIS_REGISTER_SS;
}
// These two read/modify/write operations have no dependency on the
// previous contents of memory. This predicate concerns data flow only:
// the actual operation, including its flags and faults, must stay intact.
// Require the decoded operand itself to carry the full-width result.
inline bool fixed_memory_assignment(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
    if ((ins.mnemonic!=ZYDIS_MNEMONIC_AND && ins.mnemonic!=ZYDIS_MNEMONIC_OR) ||
        ins.operand_count_visible!=2 || ins.address_width!=64 ||
        ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
        (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) return false;
    const auto &dst=ops[0],&src=ops[1];
    if (dst.type!=ZYDIS_OPERAND_TYPE_MEMORY || dst.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
        dst.actions!=(ZYDIS_OPERAND_ACTION_READ|ZYDIS_OPERAND_ACTION_WRITE) ||
        (dst.size!=8 && dst.size!=16 && dst.size!=32 && dst.size!=64) ||
        src.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return false;
    const auto mask=UINT64_MAX>>(64-dst.size);
    return (src.imm.value.u&mask)==(ins.mnemonic==ZYDIS_MNEMONIC_AND ? 0u : mask);
}
// SETcc consumes flags but unconditionally defines exactly one byte.
// Unlike a MOV it has no explicit right-hand operand.
inline bool stack_setcc(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand &dst) {
    return ins.operand_count_visible==1 && ins.meta.category==ZYDIS_CATEGORY_SETCC &&
           ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
           !(ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)) &&
           dst.size==8 && dst.actions==ZYDIS_OPERAND_ACTION_WRITE && frame_slot(dst,ins.address_width);
}
inline bool same_frame_slot(const ZydisDecodedOperand &checked,const ZydisDecodedOperand &read,unsigned address_width) {
    return frame_slot(read,address_width) && read.size==checked.size && read.mem.base==checked.mem.base &&
           read.mem.disp.value==checked.mem.disp.value;
}
inline unsigned scalar_compare_width(ZydisMnemonic m) {
    switch (m) {
    case ZYDIS_MNEMONIC_COMISD: case ZYDIS_MNEMONIC_UCOMISD:
    case ZYDIS_MNEMONIC_VCOMISD: case ZYDIS_MNEMONIC_VUCOMISD: return 64;
    case ZYDIS_MNEMONIC_COMISS: case ZYDIS_MNEMONIC_UCOMISS:
    case ZYDIS_MNEMONIC_VCOMISS: case ZYDIS_MNEMONIC_VUCOMISS: return 32;
    default: return 0;
    }
}
using FloatOperands=std::array<std::optional<std::uint64_t>,2>;
std::string float_branch_condition(const Image &image,std::uint32_t ip,ZydisMnemonic branch,const FloatOperands &values,
                                   std::optional<bool> selected={});
inline bool undefined_opcode(ZydisMnemonic mnemonic) {
    return mnemonic == ZYDIS_MNEMONIC_UD0 || mnemonic == ZYDIS_MNEMONIC_UD1 || mnemonic == ZYDIS_MNEMONIC_UD2;
}
inline bool windows_user_subsystem(std::uint16_t subsystem) { return subsystem==2 || subsystem==3; }
inline bool windows_fastfail(const ZydisDecodedInstruction &ins,std::uint16_t subsystem) {
    // The x64 Windows GUI and console ABIs reserve INT 29h for __fastfail.
    // Firmware and other PE environments can assign a different handler.
    return ins.mnemonic==ZYDIS_MNEMONIC_INT && ins.raw.imm[0].size==8 && ins.raw.imm[0].value.u==0x29 &&
           windows_user_subsystem(subsystem);
}
inline bool has_fastfail_bytes(std::span<const std::uint8_t> bytes) {
    // A byte pair can select a candidate, never prove the instruction boundary.
    for (auto it=bytes.begin();it!=bytes.end();) {
        it=std::find(it,bytes.end(),std::uint8_t{0xcd});
        if (it==bytes.end()) return false;
        if (++it!=bytes.end() && *it==0x29) return true;
    }
    return false;
}
inline bool terminal_instruction(const ZydisDecodedInstruction &ins,std::uint16_t subsystem) {
    return ins.meta.category==ZYDIS_CATEGORY_RET || ins.meta.category==ZYDIS_CATEGORY_SYSRET ||
           ins.mnemonic==ZYDIS_MNEMONIC_INT3 || ins.mnemonic==ZYDIS_MNEMONIC_HLT ||
           undefined_opcode(ins.mnemonic) || windows_fastfail(ins,subsystem);
}
inline bool nonvolatile_gpr(ZydisRegister r,bool sysv) {
    return r==ZYDIS_REGISTER_RBX || r==ZYDIS_REGISTER_RBP || (r>=ZYDIS_REGISTER_R12 && r<=ZYDIS_REGISTER_R15) ||
           (!sysv && (r==ZYDIS_REGISTER_RSI || r==ZYDIS_REGISTER_RDI));
}
inline bool win64_nonvolatile_gpr(ZydisRegister r) { return nonvolatile_gpr(r,false); }

// ZF and SF describe the scalar destination for these operations. A shift
// with a zero effective count preserves the old flags.
inline bool result_sets_zero_sign(const ZydisDecodedInstruction &ins, const ZydisDecodedOperand *ops) {
    if (!ins.operand_count_visible || ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_INC: case ZYDIS_MNEMONIC_DEC: case ZYDIS_MNEMONIC_NEG:
    case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_ADC: case ZYDIS_MNEMONIC_SBB:
    case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR:
        return true;
    case ZYDIS_MNEMONIC_SHL: case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_SAR:
        if (ins.operand_count_visible==2 && ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            const auto count=ops[1].imm.value.u & (ops[0].size==64 ? 63u : 31u);
            return count && count<ops[0].size;
        }
        return false;
    default: return false;
    }
}
std::string import_target(const Image &image, std::uint32_t ip, const ZydisDecodedInstruction &ins,
                          const ZydisDecodedOperand &operand,bool compact=false,bool repeated=false);
std::string import_thunk_name(const Image &image,std::uint32_t ip,bool compact=false,bool repeated=false);
// Ordinary PE import slots exclude delayed helper stubs and CFG dispatch.
bool ordinary_import_slot(const Image &image,std::uint32_t slot);
bool ordinary_import_transfer(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &ins,
                              const ZydisDecodedOperand &operand);
bool ordinary_import_thunk(const Image &image,std::uint32_t target);
// Raw linkage for a regular PE import in read-only storage.
std::string ordinary_import_target_name(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &ins,
                                        const ZydisDecodedOperand &operand);
std::string ordinary_import_thunk_name(const Image &image,std::uint32_t target);
std::string compact_cpp_symbol(const Image &image,std::string_view raw,bool repeated);
// A decoding session or worker owns its scratch until it leaves the
// operation. Only a trivial borrowed pointer lives in thread-local storage.
// Worker exits can overlap other decoders on MinGW. Do not run an owning
// C++ TLS destructor during thread teardown. Nested queries reuse the
// caller's workspace. Without one the decoder can always run uncached.
class DecoderScope {
    struct Cache : ZydisVisibleCache {
        Cache() {
            std::fill_n(tags, ZYDIS_VISIBLE_SLOTS, 0u);
            std::fill_n(short_valid, ZYDIS_VISIBLE_EXTENDED_SETS, 0u);
            std::fill_n(extended_state, ZYDIS_VISIBLE_EXTENDED_SETS, 0u);
        }
    };
    inline static thread_local DecoderScope *current_=nullptr;
    std::unique_ptr<Cache> cache_;
    bool tried_=false;
public:
    DecoderScope() noexcept { if (!current_) current_=this; }
    DecoderScope(const DecoderScope &)=delete;
    DecoderScope &operator=(const DecoderScope &)=delete;
    ~DecoderScope() { if (current_==this) current_=nullptr; }
    static ZydisVisibleCache *cache() noexcept {
        auto *scope=current_;
        if (!scope) return nullptr;
        if (!scope->tried_) {
            scope->cache_.reset(new (std::nothrow) Cache);
            scope->tried_=true;
        }
        return scope->cache_.get();
    }
};
struct IntelDecoder {
    ZydisDecoder decoder;
    ZydisFormatter formatter;
    IntelDecoder() {
        ZydisDecoderInit(&decoder, ZYDIS_MACHINE_MODE_LONG_64, ZYDIS_STACK_WIDTH_64);
        ZydisFormatterInit(&formatter, ZYDIS_FORMATTER_STYLE_INTEL);
        // Automatic padding also truncates a 67h-prefixed relative
        // branch to the address size. Long-mode targets retain RIP's
        // high bits. ZydisCalcAbsoluteAddress already handles EIP memory.
        ZydisFormatterSetProperty(&formatter, ZYDIS_FORMATTER_PROP_ADDR_PADDING_ABSOLUTE, 16);
    }
    static ZydisVisibleCache *operand_cache() { return DecoderScope::cache(); }
    bool read(std::span<const std::uint8_t> bytes, ZydisDecodedInstruction &ins, ZydisDecodedOperand *visible) const {
        if (!visible)
            return ZYAN_SUCCESS(ZydisDecoderDecodeInstruction(&decoder, nullptr, bytes.data(), bytes.size(), &ins));
        return ZYAN_SUCCESS(ZydisDecoderDecodeVisible(&decoder, operand_cache(), bytes.data(), bytes.size(), &ins, visible));
    }
    // These consumers use cpu_flags directly, never the flags/IP operands.
    // Keep the full decoder for every implicit register or memory effect.
    bool read_data(std::span<const std::uint8_t> bytes,ZydisDecodedInstruction &ins,
                   ZydisDecodedOperand (&ops)[ZYDIS_MAX_OPERAND_COUNT]) const {
        if (!read(bytes,ins,ops)) return false;
        if (!visible_data(ins))
            return ZYAN_SUCCESS(ZydisDecoderDecodeFull(&decoder,bytes.data(),bytes.size(),&ins,ops));
        ins.operand_count=ins.operand_count_visible;
        return true;
    }
    bool read_data_selected(std::span<const std::uint8_t> bytes,ZydisDecodedInstruction &ins,
                   ZydisDecodedOperand (&ops)[ZYDIS_MAX_OPERAND_COUNT]) const {
        if (!ZYAN_SUCCESS(ZydisDecoderDecodeSelected(&decoder,operand_cache(),bytes.data(),bytes.size(),&ins,ops)))
            return false;
        return true;
    }
};
inline const IntelDecoder &intel_decoder() {
    static const IntelDecoder config;
    return config;
}
} // namespace dfa::native
