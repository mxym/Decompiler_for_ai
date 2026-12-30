#include "language_metadata.hpp"

#include "../display/rust_symbol.hpp"
#include "../native_dispatch_targets.hpp"
#include "../native_noreturn.hpp"
#include "../native_pe_runtime.hpp"
#include "../native_runtime_contract.hpp"
#include "../native_xref_decode.hpp"

#include <bit>

namespace dfa::native::metadata {
namespace {
using xref::load_word;

bool supported(const Image &image) {
    return !image.dump && (image.is_elf() || (!image.symbols && image.pe.pe64 && image.pe.machine==0x8664));
}

bool fixed_data(const Image &image,std::uint32_t at,unsigned size) {
    return image.readonly_section(at,size) ||
        (image.is_elf() && elf_relro(image,at,size) && image.at(at).size()>=size && image.at(at,true).empty());
}

std::string at(std::uint32_t rva) {
    return "+0x"+hex_rva(rva);
}

const std::uint8_t *read_record(const Image &image,std::uint32_t rva,unsigned size) {
    return image.readonly_section(rva,size) && image.loader_unchanged(rva,size) ? image.at(rva).data() : nullptr;
}

std::uint32_t dword(const std::uint8_t *record,unsigned offset) {
    return load_word<std::uint32_t>(record+offset);
}
} // namespace

MsvcType msvc_type(const Image &image,std::uint32_t descriptor) {
    if (!descriptor || (descriptor&7) || !image.at(descriptor,true).empty()) return {};
    const auto bytes=image.at(descriptor);
    constexpr unsigned header=16;
    if (bytes.size()<=header || load_word<std::uint64_t>(bytes.data()+8)) return {};
    const auto table=image.from_va(load_word<std::uint64_t>(bytes.data()));
    if (!table || (*table&7) || !image.readonly_section(*table,8)) return {};
    const auto name=bytes.subspan(header,std::min<std::size_t>(bytes.size()-header,Budget::descriptor_name_bytes+1));
    const auto end=std::find(name.begin(),name.end(),0);
    if (end==name.end()) return {};
    const auto count=static_cast<unsigned>(end-name.begin());
    if (!image.loader_unchanged(descriptor,header+count+1)) return {};
    const std::string_view encoded{reinterpret_cast<const char *>(name.data()),count};
    auto decoded=msvc_class_name(encoded);
    if (decoded.empty()) return {};
    return {encoded,std::move(decoded)};
}

// COL signature 1 uses image-relative RVAs. The first hierarchy entry
// describes the complete type and must agree with this locator.
MsvcLocator msvc_locator(const Image &image,std::uint32_t locator) {
    const auto *p=read_record(image,locator,24);
    if (!p || dword(p,0)!=1 || dword(p,20)!=locator) return {};
    const auto offset=dword(p,4),construction=dword(p,8),type=dword(p,12),hierarchy=dword(p,16);
    const auto *h=read_record(image,hierarchy,16);
    if (offset>(1u<<24) || construction>(1u<<24) || !type || !hierarchy || !h) return {};
    const auto bases=dword(h,8),array=dword(h,12);
    if (dword(h,0) || (dword(h,4)&~7u) || !bases || bases>Budget::hierarchy_bases || !array ||
        !image.readonly_section(array,bases*4)) return {};
    const auto *first=read_record(image,array,4);
    const auto record=first ? dword(first,0) : 0;
    const auto *b=read_record(image,record,24);
    if (!record || !b || dword(b,0)!=type || dword(b,4)!=bases-1 || dword(b,8) ||
        dword(b,12)!=UINT32_MAX || dword(b,16)) return {};
    if (dword(b,20)&0x40) {
        if (!read_record(image,record,28) || dword(b,24)!=hierarchy) return {};
    }
    auto descriptor=msvc_type(image,type);
    if (descriptor.name.empty()) return {};
    return {type,hierarchy,offset,construction,std::move(descriptor.name)};
}

namespace {
std::uint32_t thrown_descriptor(const Image &image,std::uint32_t info) {
    const auto *throw_info=read_record(image,info,16);
    if (!throw_info || (dword(throw_info,0)&~7u)) return 0;
    const auto unwind=dword(throw_info,4),forward=dword(throw_info,8),array=dword(throw_info,12);
    if (forward || !array || (unwind && image.at(unwind,true).empty())) return 0;
    const auto *header=read_record(image,array,8);
    const auto count=header ? dword(header,0) : 0;
    if (!count || count>Budget::catchable_types || !image.readonly_section(array,4+count*4)) return 0;
    const auto record=dword(header,4);
    const auto *first=read_record(image,record,28);
    if (!record || !first || dword(first,8) || dword(first,12)!=UINT32_MAX || dword(first,16) ||
        dword(first,20)>INT32_MAX) return 0;
    const auto copy=dword(first,24);
    return !copy || !image.at(copy,true).empty() ? dword(first,4) : 0;
}

RuntimeCall itanium_runtime(std::string_view name) {
    if (name=="__dynamic_cast") return {RuntimeCall::GnuCast};
    if (name=="__cxa_throw") return {RuntimeCall::GnuThrow};
    return {};
}

RuntimeCall pe_import_runtime(std::string_view name) {
    if (pe_cxx_throw(name)) return {RuntimeCall::MsvcThrow};
    const auto sep=name.find('!');
    if (sep!=name.npos) {
        const auto module=name.substr(0,sep),symbol=name.substr(sep+1);
        if (pe_vcruntime(module) || pe_module_is(module,"msvcrt.dll")) {
            if (symbol=="__RTDynamicCast") return {RuntimeCall::MsvcCast};
            if (symbol=="__RTtypeid") return {RuntimeCall::MsvcTypeId};
        }
        if (pe_cxx_abi(pe_runtime(module))) return itanium_runtime(symbol);
    }
    return {};
}

std::string describe_type(const Image &image,xref::FilePointers &slots,std::uint32_t rva,bool microsoft) {
    if (!rva) return {};
    if (microsoft) {
        const auto type=msvc_type(image,rva);
        if (type.name.empty()) return {};
        return type.name+" ("+std::string(type.encoded)+" "+at(rva)+")";
    }
    const auto type=xref::itanium_type_info(image,slots,rva);
    if (type.encoded.empty()) return {};
    return type.name+" (_ZTI"+std::string(type.encoded)+" "+at(rva)+")";
}

std::string raw_symbol(const Image &image,std::uint32_t target) {
    if (image.symbols) return std::string(image.symbols->load(image).label(target));
    auto name=image.export_label(target,1024);
    if (name.empty() && image.coff) name=image.coff_label(target,1024);
    return name;
}

std::string rust_method(const Image &image,std::uint32_t target) {
    auto name=display::rust_symbol(raw_symbol(image,target));
    return name.starts_with('<') && name.find(" as ")!=name.npos ? name : std::string{};
}

struct RustHeader {
    static constexpr unsigned bytes=24;
    std::uint64_t size,align;
    std::uint32_t drop;
};

std::optional<RustHeader> rust_vtable_header(const Image &image,xref::FilePointers &slots,std::uint32_t base) {
    if ((base&7) || !fixed_data(image,base,RustHeader::bytes) || !image.loader_unchanged(base+8,16)) return {};
    const auto *p=image.at(base).data();
    const auto size=load_word<std::uint64_t>(p+8),align=load_word<std::uint64_t>(p+16);
    if (size>INT64_MAX || align>INT64_MAX || !std::has_single_bit(align) || (size&(align-1))) return {};
    if (const auto code=slots.get(base)) return RustHeader{size,align,*code};
    if (load_word<std::uint64_t>(p) || !image.loader_unchanged(base,8)) return {};
    return RustHeader{size,align,0};
}

std::string rust_table(const Image &image,xref::FilePointers &slots,const xref::FixedTransferSlot &witness,
                       bool receiver_pair) {
    const auto [base,slot,target]=witness;
    if ((slot&7) || slot<base || slot-base<RustHeader::bytes || !fixed_data(image,base,slot-base+8)) return {};
    const auto header=rust_vtable_header(image,slots,base);
    if (!header) return {};
    const auto method=rust_method(image,target);
    if (!receiver_pair && method.empty()) return {};
    const auto constants=header->drop ? 8u : 0u;
    if (!image.is_elf() && !xref::pe_unrelocated_metadata(image,base+constants,RustHeader::bytes-constants)) return {};
    return " ; possible Rust dyn Trait vtable "+at(base)+" (drop="+(header->drop ? at(header->drop) : "null")+
        ", size="+std::to_string(header->size)+", align="+std::to_string(header->align)+") [0x"+hex_rva(slot-base)+"] => "+at(target)+
        (method.empty() ? "" : " "+method);
}

std::string cxx_table(const Image &image,xref::FilePointers &slots,const xref::FixedTransferSlot &witness) {
    const auto base=witness.base,slot=witness.slot;
    if (base<16 || (base&7) || (slot&7) || slot<base) return {};
    auto type=slots.mapped(base-8);
    if (!type && image.is_elf()) {
        const auto *binding=elf_class_binding(image,base-8);
        if (binding && binding->kind==ElfClassBinding::TypeInfo && binding->target) type=binding->target;
    }
    if (!type) return {};
    if (!image.symbols) {
        if (const auto locator=msvc_locator(image,*type);locator.type) {
            auto note=" ; MSVC vftable "+at(base)+" COL "+at(*type)+" "+locator.name+
                " TypeDescriptor "+at(locator.type);
            if (locator.offset) note+=" subobject +0x"+hex_rva(locator.offset);
            if (locator.construction_offset) note+=" construction displacement +0x"+hex_rva(locator.construction_offset);
            return note;
        }
    }
    if (!fixed_data(image,base-16,8) || !image.loader_unchanged(base-16,8)) return {};
    const auto top=load_word<std::int64_t>(image.at(base-16).data());
    if (top>0 || top<-(1<<24) || (top&7)) return {};
    const auto info=xref::itanium_type_info(image,slots,*type);
    if (info.encoded.empty()) return {};
    auto note=" ; Itanium vtable address point "+at(base)+" _ZTI"+std::string(info.encoded)+" "+at(*type);
    const auto symbol="_ZTV"+std::string(info.encoded);
    if (raw_symbol(image,base-16)==symbol) note+=" "+symbol;
    if (!info.name.empty()) note+=" "+info.name;
    if (top) note+=" subobject +0x"+hex_rva(-top);
    if (image.is_elf()) note+=" (if locally bound)";
    return note;
}
} // namespace

bool rust_vtable_seed(const Image &image,xref::FilePointers &slots,const FlowInstruction &op) {
    if (!supported(image) || image.legacy_text || op.length!=7 || op.flow!=Flow::Next) return false;
    const auto bytes=image.at(op.ip,true);
    if (bytes.size()<7 || (bytes[0]&0xf8)!=0x48 || bytes[1]!=0x8d || (bytes[2]&0xc7)!=0x05) return false;
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand operands[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    if (!intel_decoder().read(bytes,ins,operands) || ins.length!=op.length) return false;
    const auto table=xref::static_address(image,op.ip,ins,operands[1]);
    return table && rust_vtable_header(image,slots,*table) &&
           std::uint64_t(*table)+RustHeader::bytes<image.pe.image_size && slots.get(*table+RustHeader::bytes);
}

RuntimeCall runtime_call(const Image &image,std::uint32_t site,bool terminal) {
    if (!supported(image) || image.legacy_text || !image.has_imports()) return {};
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    if (!intel_decoder().read(image.at(site,true),ins,args) || ins.mnemonic!=ZYDIS_MNEMONIC_CALL ||
        ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_count_visible!=1) return {};
    const bool direct=ins.raw.imm[0].is_relative;
    auto target=site;
    if (direct) {
        const auto address=std::int64_t(site)+ins.length+ins.raw.imm[0].value.s;
        if (address<=0 || address>=image.pe.image_size) return {};
        target=static_cast<std::uint32_t>(address);
    }
    RuntimeCall result;
    if (image.is_elf()) {
        const auto transfer=sysv_transfer(image,target,direct);
        if (transfer) {
            const auto name=elf_relocation_name(image,transfer->slot,ElfBinding::FunctionImport);
            result=itanium_runtime(name);
            if (result && direct && (!image.readonly_section(target,transfer->length,true) ||
                                    !image.loader_unchanged(target,transfer->length))) return {};
        }
    } else if (direct) {
        result=pe_import_runtime(ordinary_import_thunk_name(image,target));
        if (!result && terminal && NoReturnCalls(image).cpp_throw_wrapper(target)) result={RuntimeCall::MsvcThrow,true};
    } else result=pe_import_runtime(ordinary_import_target_name(image,site,ins,args[0]));
    if (result && image.readonly_section(site,ins.length,true) && image.loader_unchanged(site,ins.length)) return result;
    return {};
}

std::string runtime_evidence(const Image &image,const xref::TransferPaths &paths,std::uint32_t site,RuntimeCall call) {
    if (!call) return {};
    auto rva=[&](unsigned reg) -> std::uint32_t {
        const auto value=paths.exact_register(image,site,reg);
        return value ? image.from_va(*value).value_or(0) : 0;
    };
    xref::FilePointers slots(image);
    const bool microsoft=call.kind==RuntimeCall::MsvcCast || call.kind==RuntimeCall::MsvcThrow;
    if (call.kind==RuntimeCall::MsvcTypeId) return "MSVC RTTI typeid requests the object's dynamic TypeDescriptor";
    if (call.kind==RuntimeCall::MsvcThrow) {
        const auto info=rva(2);
        const auto type=describe_type(image,slots,thrown_descriptor(image,info),true);
        if (type.empty()) return {};
        return "MSVC throw "+type+" via ThrowInfo "+at(info)+(call.local_throw ? " (local C++ throw wrapper)" : "");
    }
    if (call.kind==RuntimeCall::GnuThrow) {
        const auto type=describe_type(image,slots,rva(image.is_elf() ? 6 : 2),false);
        return type.empty() ? std::string{} : "Itanium throw "+type+(image.is_elf() ? " (if locally bound)" : "");
    }
    const auto from=describe_type(image,slots,rva(microsoft ? 8 : image.is_elf() ? 6 : 2),microsoft);
    const auto to=describe_type(image,slots,rva(microsoft ? 9 : image.is_elf() ? 2 : 8),microsoft);
    if (from.empty() || to.empty()) return {};
    return std::string(microsoft ? "MSVC" : "Itanium")+" dynamic_cast "+from+" to "+to+
        (image.is_elf() ? " (if locally bound)" : "");
}

std::string fixed_slot_evidence(const Image &image,xref::FilePointers &slots,
                                std::span<const xref::FixedTransferSlot> witnesses,bool receiver_pair) {
    if (!supported(image) || image.legacy_text || witnesses.empty() || !witnesses.front().base) return {};
    std::array<xref::FixedTransferSlot,Budget::slot_witnesses> ordered{};
    const auto size=std::min(witnesses.size(),ordered.size());
    std::copy_n(witnesses.begin(),size,ordered.begin());
    std::sort(ordered.begin(),ordered.begin()+size);
    std::string note;
    for (const auto &witness:ordered) {
        if (!witness.base) continue;
        auto row=cxx_table(image,slots,witness);
        if (row.empty()) row=rust_table(image,slots,witness,receiver_pair);
        note+=row;
    }
    return note;
}
} // namespace dfa::native::metadata
