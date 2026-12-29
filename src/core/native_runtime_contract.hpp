#pragma once
#include "native_image.hpp"
#include "native_elf.hpp"
#include "native_micro_ir.hpp"
#include <utility>

namespace dfa::native {

// The ELF reader has already checked the relocation, provider and
// version need for these slots. The two views refer to its static table.
struct SysVImport {
    std::uint32_t slot;
    std::string_view name,inputs;
    std::string label;
    unsigned length; // size of the whole transfer, including ENDBR64
};

// A local name or an arbitrary jump through a GOT-sized cell is not a
// declaration. Match the exact imported symbol at an actual RIP-relative
// call or at the terminal jump of an independently identified thunk.
struct SysVTransfer { std::uint32_t slot; unsigned length; };
inline std::optional<SysVTransfer> sysv_transfer(const Image &image,std::uint32_t ip,bool thunk,
                                                 const MicroIR *program=nullptr,
                                                 const MicroInstruction *call=nullptr) {
    if (!image.is_elf()) return {};
    const auto start=ip;
    auto bytes=image.at(ip,true);
    if (thunk && bytes.size()>=4 && bytes[0]==0xf3 && bytes[1]==0x0f && bytes[2]==0x1e && bytes[3]==0xfa) {
        if (ip>UINT32_MAX-4) return {};
        ip+=4;
        bytes=bytes.subspan(4);
    }
    if (bytes.empty() || (bytes[0]!=0xff && bytes[0]!=0xf2)) return {};
    const auto verify=[&](const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v) -> std::optional<SysVTransfer> {
        if (ins.operand_count_visible!=1 || ins.mnemonic!=(thunk ? ZYDIS_MNEMONIC_JMP : ZYDIS_MNEMONIC_CALL) ||
            ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.address_width!=64 ||
            (ins.attributes&(ZYDIS_ATTRIB_HAS_SEGMENT|ZYDIS_ATTRIB_HAS_LOCK)) ||
            v[0].type!=ZYDIS_OPERAND_TYPE_MEMORY || v[0].mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
            v[0].size!=64 || v[0].mem.base!=ZYDIS_REGISTER_RIP || v[0].mem.index!=ZYDIS_REGISTER_NONE) return {};
        const auto slot=std::int64_t(ip)+ins.length+v[0].mem.disp.value;
        if (slot<0 || slot>UINT32_MAX) return {};
        return SysVTransfer{static_cast<std::uint32_t>(slot),ip-start+ins.length};
    };
    if (!thunk && call) return verify(call->ins,call->op);
    if (program) {
        const auto op=program->read(image,ip);
        if (!op || op.operands.empty()) return {};
        return verify(*op.ins,op.operands.data());
    }
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    if (!intel_decoder().read(bytes,ins,v)) return {};
    return verify(ins,v);
}

// An already restored frame can end with a tail jump through a loader
// thunk. The PLT need not have a separate FDE. The relocation proves
// the external declaration, never the final value in a writable GOT.
inline bool sysv_import_thunk(const Image &image,std::uint32_t pc) {
    const auto link=sysv_transfer(image,pc,true);
    if (!link || !image.readonly_section(pc,link->length,true) ||
        !image.loader_unchanged(pc,link->length)) return false;
    const auto name=elf_relocation_name(image,link->slot,ElfBinding::FunctionImport);
    if (name.empty()) return false;
    const auto label=image.import_slot_name(link->slot);
    return label.starts_with("got:") && std::string_view(label).substr(4)==name;
}

inline std::optional<SysVImport> sysv_runtime_import(const Image &image,std::uint32_t ip,bool thunk,
                                                      const MicroIR *program=nullptr,
                                                      const MicroInstruction *call=nullptr) {
    const auto link=sysv_transfer(image,ip,thunk,program,call);
    if (!link) return {};
    const auto &libc=image.nonreturning_imports().libc;
    const auto it=std::ranges::lower_bound(libc,link->slot,{},&NoReturnImports::LibcSlot::slot);
    if (it==libc.end() || it->slot!=link->slot) return {};
    auto label=image.import_slot_name(it->slot);
    if (!label.starts_with("got:") || std::string_view(label).substr(4)!=it->name) return {};
    return SysVImport{it->slot,it->name,it->inputs,std::move(label),link->length};
}

enum class RuntimeWrite : std::uint8_t { Unknown, Read, Copy, Wide, Fill, WideFill, CheckedCopy, CheckedFill };
enum class RuntimeProvider : std::uint8_t { WinCRT, VCRuntime, SysVLibc };

// These effects are on the caller's stack, conditional on normal return.
// Check the module and import binding before consulting the declaration.
inline RuntimeWrite runtime_footprint(RuntimeProvider provider,std::string_view symbol) {
    if (symbol=="memset") return RuntimeWrite::Fill;
    if (symbol=="memcpy" || symbol=="memmove") return RuntimeWrite::Copy;
    if (symbol=="memcmp" || symbol=="memchr") return RuntimeWrite::Read;
    if (provider==RuntimeProvider::VCRuntime) return RuntimeWrite::Unknown;
    if (symbol=="strncpy") return RuntimeWrite::Copy;
    if (symbol=="wmemset") return RuntimeWrite::WideFill;
    if (symbol=="wmemcpy" || symbol=="wmemmove" || symbol=="wcsncpy") return RuntimeWrite::Wide;
    for (const auto label:{"strlen","strnlen","strcmp","strncmp","strchr","strrchr","strstr",
                           "wcslen","wcsnlen","wcscmp","wcsncmp","wcschr","wcsrchr","wcsstr","wmemcmp","wmemchr"})
        if (symbol==label) return RuntimeWrite::Read;
    if (provider==RuntimeProvider::SysVLibc) {
        if (symbol=="__memcpy_chk" || symbol=="__memmove_chk" || symbol=="__strncpy_chk")
            return RuntimeWrite::CheckedCopy;
        if (symbol=="__memset_chk") return RuntimeWrite::CheckedFill;
        if (symbol=="__memcmpeq" || symbol=="memrchr" || symbol=="memmem" || symbol=="strchrnul")
            return RuntimeWrite::Read;
    }
    return RuntimeWrite::Unknown;
}
} // namespace dfa::native
