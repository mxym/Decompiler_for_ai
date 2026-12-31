#include "language_metadata.hpp"

#include "../display/rust_symbol.hpp"
#include "../native_dispatch_targets.hpp"
#include "../native_exception.hpp"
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

// Match decoded operands and linked branch destinations. This is a
// deliberately bounded Win64 RTTI ABI idiom, with relocation-independent
// tests for the data records and imports used by its nonlocal calls.
struct RttiOperand {
    enum Kind { Register, Immediate, Memory };
    Kind kind;
    ZydisRegister reg;
    std::int64_t value=0;
    unsigned bits=0;
    ZydisRegister index=ZYDIS_REGISTER_NONE;
    unsigned scale=0;

    bool matches(const ZydisDecodedOperand &v,bool address=false) const {
        if (kind==Register) return v.type==ZYDIS_OPERAND_TYPE_REGISTER && v.reg.value==reg;
        if (kind==Immediate) return v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !v.imm.is_relative &&
                                   v.imm.value.s==value;
        return v.type==ZYDIS_OPERAND_TYPE_MEMORY &&
            v.mem.type==(address ? ZYDIS_MEMOP_TYPE_AGEN : ZYDIS_MEMOP_TYPE_MEM) &&
            v.mem.base==reg && v.mem.index==index && (!scale || v.mem.scale==scale) &&
            v.mem.disp.value==value && (!bits || v.size==bits);
    }
};
RttiOperand reg(ZydisRegister r) { return {RttiOperand::Register,r}; }
RttiOperand imm(std::int64_t v) { return {RttiOperand::Immediate,ZYDIS_REGISTER_NONE,v}; }
RttiOperand mem(ZydisRegister r,std::int64_t d=0,unsigned bits=0,
                ZydisRegister index=ZYDIS_REGISTER_NONE,unsigned scale=0) {
    return {RttiOperand::Memory,r,d,bits,index,scale};
}

struct RttiCursor {
    const Image &image;
    std::uint32_t ip,begin,end;
    unsigned &remaining;
    std::uint32_t last=0;
    ZydisDecodedInstruction ins{};
    ZydisDecodedOperand operands[ZYDIS_MAX_OPERAND_COUNT_VISIBLE]{};

    bool read(ZydisMnemonic mnemonic,unsigned count) {
        if (!remaining || ip<begin || ip>=end) return false;
        --remaining;
        if (!intel_decoder().read(image.at(ip,true),ins,operands) || ins.mnemonic!=mnemonic ||
            ins.operand_count_visible!=count || ins.length>end-ip || ins.address_width!=64 ||
            (ins.attributes&(ZYDIS_ATTRIB_HAS_SEGMENT|ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_REP|
                             ZYDIS_ATTRIB_HAS_REPE|ZYDIS_ATTRIB_HAS_REPNE)) ||
            !image.readonly_section(ip,ins.length,true) || !image.loader_unchanged(ip,ins.length)) return false;
        last=ip;
        ip+=ins.length;
        return true;
    }
    bool op(ZydisMnemonic mnemonic,std::initializer_list<RttiOperand> expected={}) {
        if (!read(mnemonic,static_cast<unsigned>(expected.size()))) return false;
        return std::equal(expected.begin(),expected.end(),operands,[&](auto a,const auto &b){
            return a.matches(b,mnemonic==ZYDIS_MNEMONIC_LEA);
        });
    }
    bool mov(RttiOperand dst,RttiOperand src) { return op(ZYDIS_MNEMONIC_MOV,{dst,src}); }
    bool sign_extend(RttiOperand dst,RttiOperand src) { return op(ZYDIS_MNEMONIC_MOVSXD,{dst,src}); }
    std::uint32_t relative_target() const {
        if (!ins.raw.imm[0].is_relative) return 0;
        const auto target=std::int64_t(ip)+ins.raw.imm[0].value.s;
        return target>0 && target<image.pe.image_size ? static_cast<std::uint32_t>(target) : 0;
    }
    std::uint32_t branch(ZydisMnemonic mnemonic) {
        if (!read(mnemonic,1)) return 0;
        const auto target=relative_target();
        return target>=begin && target<end ? target : 0;
    }
    std::uint32_t direct_call() {
        return read(ZYDIS_MNEMONIC_CALL,1) && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR ? relative_target() : 0;
    }
    std::string imported_call() const {
        if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return {};
        if (const auto target=relative_target()) return ordinary_import_thunk_name(image,target);
        return ordinary_import_target_name(image,last,ins,operands[0]);
    }
    std::uint32_t lea_data(ZydisRegister dst) {
        if (!read(ZYDIS_MNEMONIC_LEA,2) || !reg(dst).matches(operands[0]) ||
            operands[1].type!=ZYDIS_OPERAND_TYPE_MEMORY || operands[1].mem.base!=ZYDIS_REGISTER_RIP)
            return 0;
        return xref::static_address(image,last,ins,operands[1]).value_or(0);
    }
};

bool pc_to_image(RttiCursor &cursor) {
    if (!cursor.read(ZYDIS_MNEMONIC_CALL,1)) return false;
    const auto name=cursor.imported_call();
    const auto sep=name.find('!');
    if (sep==name.npos || std::string_view(name).substr(sep+1)!="RtlPcToFileHeader") return false;
    const auto module=std::string_view(name).substr(0,sep);
    return pe_module_is(module,"kernel32.dll") || pe_module_is(module,"kernelbase.dll") ||
           pe_module_is(module,"ntdll.dll");
}

bool rtti_throw(RttiCursor cursor,std::int64_t object,std::string_view type) {
    constexpr auto rdx=ZYDIS_REGISTER_RDX,rcx=ZYDIS_REGISTER_RCX,rsp=ZYDIS_REGISTER_RSP;
    const auto message=cursor.lea_data(rdx);
    if (!message || !cursor.image.readonly_section(message,1) ||
        !cursor.op(ZYDIS_MNEMONIC_LEA,{reg(rcx),mem(rsp,object)})) return false;
    const auto construct=cursor.direct_call();
    if (!construct || cursor.image.at(construct,true).empty()) return false;
    const auto info=cursor.lea_data(rdx);
    if (!info || msvc_type(cursor.image,thrown_descriptor(cursor.image,info)).encoded!=type ||
        !cursor.op(ZYDIS_MNEMONIC_LEA,{reg(rcx),mem(rsp,object)}) ||
        !cursor.read(ZYDIS_MNEMONIC_CALL,1)) return false;
    if (pe_cxx_throw(cursor.imported_call())) return true;
    const auto target=cursor.relative_target();
    return target && NoReturnCalls(cursor.image).cpp_throw_wrapper(target);
}

bool rtti_fault_exit(RttiCursor cursor,const Image::RuntimePiece &owner,std::int64_t object) {
    if (!owner.handler) return !owner.handler_flags;
    const auto paths=ExceptionRootScan(cursor.image).describe(owner,false);
    if (!paths.seh_roots || paths.split_incomplete) return false;
    std::uint32_t handler=0;
    for (const auto &path:paths.paths) {
        if (path.kind=="filter") continue;
        if (path.kind!="except" || !path.filter || path.pc_incomplete || path.exits_incomplete ||
            (handler && path.entry!=handler)) return false;
        handler=path.entry;
    }
    cursor.ip=handler;
    return handler && rtti_throw(cursor,object,".?AV__non_rtti_object@std@@");
}

bool static_typeid(RttiCursor c,const Image::RuntimePiece &owner) {
    constexpr auto rax=ZYDIS_REGISTER_RAX,rbx=ZYDIS_REGISTER_RBX,rcx=ZYDIS_REGISTER_RCX;
    constexpr auto rdx=ZYDIS_REGISTER_RDX,rsp=ZYDIS_REGISTER_RSP;
    constexpr auto signature=0, type_rva=12, self_rva=20;
    constexpr auto frame=64, image_base_home=80, exception_object=32;
    if (!c.op(ZYDIS_MNEMONIC_PUSH,{reg(rbx)}) || !c.op(ZYDIS_MNEMONIC_SUB,{reg(rsp),imm(frame)}) ||
        !c.op(ZYDIS_MNEMONIC_TEST,{reg(rcx),reg(rcx)})) return false;
    const auto null_object=c.branch(ZYDIS_MNEMONIC_JZ);
    if (!null_object || !c.op(ZYDIS_MNEMONIC_MOV,{reg(rax),mem(rcx)}) ||
        !c.op(ZYDIS_MNEMONIC_MOV,{reg(rbx),mem(rax,-8)}) ||
        !c.op(ZYDIS_MNEMONIC_MOV,{reg(rcx),reg(rbx)}) ||
        !c.op(ZYDIS_MNEMONIC_CMP,{mem(rbx,signature,32),imm(0)})) return false;
    const auto relative_locator=c.branch(ZYDIS_MNEMONIC_JNZ);
    if (!relative_locator ||
        !c.op(ZYDIS_MNEMONIC_LEA,{reg(rdx),mem(rsp,image_base_home)}) || !pc_to_image(c) ||
        !c.op(ZYDIS_MNEMONIC_MOV,{reg(rcx),reg(rax)}) ||
        !c.op(ZYDIS_MNEMONIC_MOV,{mem(rsp,image_base_home),reg(rax)})) return false;
    const auto type=c.branch(ZYDIS_MNEMONIC_JMP);
    if (!type || relative_locator!=c.ip ||
        !c.op(ZYDIS_MNEMONIC_MOVSXD,{reg(rax),mem(rbx,self_rva,32)}) ||
        !c.op(ZYDIS_MNEMONIC_SUB,{reg(rcx),reg(rax)}) || type!=c.ip ||
        !c.op(ZYDIS_MNEMONIC_MOVSXD,{reg(rax),mem(rbx,type_rva,32)}) ||
        !c.op(ZYDIS_MNEMONIC_ADD,{reg(rax),reg(rcx)})) return false;
    const auto missing_type=c.branch(ZYDIS_MNEMONIC_JZ);
    if (!missing_type || !c.op(ZYDIS_MNEMONIC_ADD,{reg(rsp),imm(frame)}) ||
        !c.op(ZYDIS_MNEMONIC_POP,{reg(rbx)}) || !c.op(ZYDIS_MNEMONIC_RET) ||
        null_object!=c.ip) return false;
    auto missing=c;
    missing.ip=missing_type;
    return rtti_throw(c,exception_object,".?AVbad_typeid@std@@") &&
           rtti_throw(missing,exception_object,".?AV__non_rtti_object@std@@") &&
           rtti_fault_exit(c,owner,exception_object);
}

// The three x64 class-hierarchy searches resolve image-relative base
// descriptors and compare both type arguments within the traversal.
// Require a closed leaf and both checks, in addition to the surrounding
// helper's argument setup, hierarchy flags and resulting PMD adjustment.
enum class RttiSearch { Single, Multiple, Virtual };
bool rtti_search(const Image &image,std::uint32_t entry,RttiSearch kind) {
    const auto owner=image.runtime_piece(entry);
    if (!owner || owner->entry!=entry || owner->begin!=entry || owner->handler || !owner->win64_unwind ||
        !xref::pe_unrelocated_metadata(image,entry,owner->end-entry))
        return false;
    const auto listing=discover_local_body(image,{entry,owner->end},Budget::static_rtti_search_instructions,0,LocalBody::Leaf);
    if (listing.ops.empty() || !listing.partial.empty() || listing.resume || listing.overlapping ||
        listing.malformed || listing.truncated || listing.apx) return false;
    constexpr auto rax=ZYDIS_REGISTER_RAX,rcx=ZYDIS_REGISTER_RCX,r8=ZYDIS_REGISTER_R8,r9=ZYDIS_REGISTER_R9;
    constexpr auto r10=ZYDIS_REGISTER_R10,rsi=ZYDIS_REGISTER_RSI,r13=ZYDIS_REGISTER_R13,r14=ZYDIS_REGISTER_R14;
    const auto base=kind==RttiSearch::Single ? r9 : kind==RttiSearch::Multiple ? r10 : rsi;
    const auto source=kind==RttiSearch::Single ? r14 : r13;
    const auto target=kind==RttiSearch::Single ? r8 : kind==RttiSearch::Multiple ? r14 : rcx;
    bool loop=false,source_check=false,target_check=false,returned=false;
    unsigned array_registers=0,indexed_registers=0;
    unsigned remaining=Budget::static_rtti_search_evidence;
    for (const auto &row:listing.ops) {
        if (row.flow==Flow::Call || row.flow==Flow::IndirectJump ||
            ((row.flow==Flow::Jump || row.flow==Flow::Conditional) && (row.target<entry || row.target>=owner->end)))
            return false;
        loop|=row.flow==Flow::Conditional && row.target<row.ip;
        RttiCursor c{image,row.ip,entry,owner->end,remaining};
        if (row.flow==Flow::Stop) {
            if (!c.op(ZYDIS_MNEMONIC_RET)) return false;
            returned=true;
            continue;
        }
        // Only spend the matched-sequence budget on a signed dword load.
        if (const auto bytes=image.at(row.ip,true); bytes.size()<2 || bytes[1]!=0x63) continue;
        if (!c.read(ZYDIS_MNEMONIC_MOVSXD,2)) continue;
        const auto &v=c.operands[1];
        if (c.operands[0].type==ZYDIS_OPERAND_TYPE_REGISTER && mem(rax,12,32,base,1).matches(v)) {
            const auto dst=gpr_number(c.operands[0].reg.value);
            if (dst>=0) array_registers|=1u<<dst;
        }
        if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && v.mem.type==ZYDIS_MEMOP_TYPE_MEM &&
            v.size==32 && v.mem.scale==4 && !v.mem.disp.value) {
            const auto array=gpr_number(v.mem.base);
            if (array>=0) indexed_registers|=1u<<array;
        }
        if (!reg(rax).matches(c.operands[0]) || v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.mem.disp.value ||
            v.mem.type!=ZYDIS_MEMOP_TYPE_MEM || v.size!=32 ||
            (v.mem.index!=ZYDIS_REGISTER_NONE && (v.mem.index!=base || v.mem.scale!=1))) continue;
        if (kind==RttiSearch::Virtual) {
            auto with_spill=c;
            if (with_spill.mov(reg(rcx),mem(ZYDIS_REGISTER_RSP,112))) c.ip=with_spill.ip;
        }
        if (!c.op(ZYDIS_MNEMONIC_ADD,{reg(rax),reg(base)}) || !c.read(ZYDIS_MNEMONIC_CMP,2) ||
            !reg(rax).matches(c.operands[0])) continue;
        source_check|=reg(source).matches(c.operands[1]);
        target_check|=reg(target).matches(c.operands[1]);
    }
    return returned && loop && (array_registers&indexed_registers) && source_check && target_check;
}

bool static_cast_helper(RttiCursor c,const Image::RuntimePiece &owner) {
    constexpr auto rax=ZYDIS_REGISTER_RAX,rbx=ZYDIS_REGISTER_RBX,rcx=ZYDIS_REGISTER_RCX;
    constexpr auto rdx=ZYDIS_REGISTER_RDX,rsi=ZYDIS_REGISTER_RSI,rdi=ZYDIS_REGISTER_RDI,rsp=ZYDIS_REGISTER_RSP;
    constexpr auto r8=ZYDIS_REGISTER_R8,r9=ZYDIS_REGISTER_R9,r11=ZYDIS_REGISTER_R11,r12=ZYDIS_REGISTER_R12;
    constexpr auto r13=ZYDIS_REGISTER_R13,r14=ZYDIS_REGISTER_R14,r15=ZYDIS_REGISTER_R15;
    constexpr auto eax=ZYDIS_REGISTER_EAX,ebx=ZYDIS_REGISTER_EBX,edx=ZYDIS_REGISTER_EDX;
    constexpr auto ecx=ZYDIS_REGISTER_ECX,cl=ZYDIS_REGISTER_CL;
    constexpr auto frame=80, image_base_home=128, reference_arg=160, exception_object=48;
    constexpr auto col_offset=4,col_cd_offset=8,col_hierarchy=16,col_self=20;
    constexpr auto pmd_mdisp=8,pmd_pdisp=12,pmd_vdisp=16;
    if (!c.mov(mem(rsp,16),reg(rbx)) || !c.mov(mem(rsp,24),reg(rsi))) return false;
    const std::array saved={rdi,r12,r13,r14,r15};
    for (const auto r:saved) if (!c.op(ZYDIS_MNEMONIC_PUSH,{reg(r)})) return false;
    if (!c.op(ZYDIS_MNEMONIC_SUB,{reg(rsp),imm(frame)}) ||
        !c.mov(reg(r15),reg(r9)) || !c.mov(reg(r12),reg(r8)) ||
        !c.sign_extend(reg(r13),reg(edx)) || !c.mov(reg(rsi),reg(rcx)) ||
        !c.op(ZYDIS_MNEMONIC_XOR,{reg(ebx),reg(ebx)}) ||
        !c.op(ZYDIS_MNEMONIC_TEST,{reg(rcx),reg(rcx)})) return false;
    const auto nonnull=c.branch(ZYDIS_MNEMONIC_JNZ);
    if (!nonnull || !c.op(ZYDIS_MNEMONIC_XOR,{reg(eax),reg(eax)})) return false;
    const auto restore=c.ip;
    if (!c.op(ZYDIS_MNEMONIC_LEA,{reg(r11),mem(rsp,frame)}) ||
        !c.mov(reg(rbx),mem(r11,56)) || !c.mov(reg(rsi),mem(r11,64)) || !c.mov(reg(rsp),reg(r11)))
        return false;
    for (auto i=saved.rbegin();i!=saved.rend();++i) if (!c.op(ZYDIS_MNEMONIC_POP,{reg(*i)})) return false;
    if (!c.op(ZYDIS_MNEMONIC_RET) || c.ip!=nonnull ||
        !c.mov(reg(rax),mem(rcx)) || !c.mov(reg(rdi),mem(rax,-8)) ||
        !c.mov(reg(eax),mem(rdi,col_cd_offset)) || !c.op(ZYDIS_MNEMONIC_SUB,{reg(rcx),reg(rax)}) ||
        !c.op(ZYDIS_MNEMONIC_NEG,{reg(eax)}) || !c.op(ZYDIS_MNEMONIC_SBB,{reg(eax),reg(eax)}) ||
        !c.op(ZYDIS_MNEMONIC_AND,{reg(eax),mem(rcx)}) || !c.sign_extend(reg(rcx),reg(eax)) ||
        !c.mov(reg(r14),reg(rsi)) || !c.op(ZYDIS_MNEMONIC_SUB,{reg(r14),reg(rcx)}) ||
        !c.mov(reg(eax),mem(rdi,col_offset)) || !c.op(ZYDIS_MNEMONIC_SUB,{reg(r14),reg(rax)}) ||
        !c.op(ZYDIS_MNEMONIC_CMP,{mem(rdi,0,32),reg(ebx)})) return false;
    const auto relative_locator=c.branch(ZYDIS_MNEMONIC_JNZ);
    if (!relative_locator || !c.op(ZYDIS_MNEMONIC_LEA,{reg(rdx),mem(rsp,image_base_home)}) ||
        !c.mov(reg(rcx),reg(rdi)) || !pc_to_image(c) || !c.mov(reg(r9),reg(rax)) ||
        !c.mov(mem(rsp,image_base_home),reg(rax))) return false;
    const auto hierarchy=c.branch(ZYDIS_MNEMONIC_JMP);
    if (!hierarchy || relative_locator!=c.ip || !c.sign_extend(reg(rax),mem(rdi,col_self,32)) ||
        !c.mov(reg(r9),reg(rdi)) || !c.op(ZYDIS_MNEMONIC_SUB,{reg(r9),reg(rax)}) ||
        hierarchy!=c.ip || !c.sign_extend(reg(rax),mem(rdi,col_hierarchy,32)) ||
        !c.mov(reg(ecx),mem(rax,4,32,r9,1)) || !c.op(ZYDIS_MNEMONIC_TEST,{reg(cl),imm(1)}))
        return false;
    const auto multiple=c.branch(ZYDIS_MNEMONIC_JNZ);
    if (!multiple || !c.mov(reg(r8),reg(r15)) || !c.mov(reg(rdx),reg(r12)) || !c.mov(reg(rcx),reg(rdi)))
        return false;
    const auto single_search=c.direct_call();
    const auto result=c.branch(ZYDIS_MNEMONIC_JMP);
    if (!single_search || !result || c.ip!=multiple ||
        !c.op(ZYDIS_MNEMONIC_SUB,{reg(rsi),reg(r13)}) ||
        !c.op(ZYDIS_MNEMONIC_SUB,{reg(rsi),reg(r14)}) ||
        !c.mov(mem(rsp,40),reg(r9)) || !c.mov(reg(r8),reg(r12)) || !c.mov(reg(rdx),reg(rdi)) ||
        !c.mov(mem(rsp,32),reg(r15)) || !c.mov(reg(r9),reg(rsi)) ||
        !c.op(ZYDIS_MNEMONIC_TEST,{reg(cl),imm(2)}) || !c.mov(reg(rcx),reg(r14))) return false;
    const auto virtual_bases=c.branch(ZYDIS_MNEMONIC_JNZ);
    const auto multiple_search=c.direct_call();
    if (!virtual_bases || !multiple_search || c.branch(ZYDIS_MNEMONIC_JMP)!=result || c.ip!=virtual_bases)
        return false;
    const auto virtual_search=c.direct_call();
    if (!virtual_search || c.ip!=result || !c.mov(reg(r9),reg(rax)) ||
        !c.op(ZYDIS_MNEMONIC_TEST,{reg(rax),reg(rax)})) return false;
    const auto found=c.branch(ZYDIS_MNEMONIC_JNZ);
    if (!found || !c.op(ZYDIS_MNEMONIC_CMP,{mem(rsp,reference_arg,32),reg(ebx)})) return false;
    const auto bad_cast=c.branch(ZYDIS_MNEMONIC_JNZ);
    if (!bad_cast || !c.op(ZYDIS_MNEMONIC_XOR,{reg(eax),reg(eax)}) ||
        c.branch(ZYDIS_MNEMONIC_JMP)!=restore || c.ip!=found ||
        !c.op(ZYDIS_MNEMONIC_CMP,{mem(r9,pmd_pdisp,32),reg(ebx)})) return false;
    const auto nonvirtual=c.branch(ZYDIS_MNEMONIC_JL);
    if (!nonvirtual || !c.sign_extend(reg(rdx),mem(r9,pmd_pdisp,32)) ||
        !c.sign_extend(reg(rcx),mem(r9,pmd_vdisp,32)) || !c.mov(reg(rax),mem(r14,0,64,rdx,1)) ||
        !c.sign_extend(reg(rbx),mem(rcx,0,32,rax,1)) || !c.op(ZYDIS_MNEMONIC_ADD,{reg(rbx),reg(rdx)}) ||
        c.ip!=nonvirtual || !c.sign_extend(reg(rax),mem(r9,pmd_mdisp,32)) ||
        !c.op(ZYDIS_MNEMONIC_ADD,{reg(rax),reg(r14)}) || !c.op(ZYDIS_MNEMONIC_ADD,{reg(rax),reg(rbx)}) ||
        c.branch(ZYDIS_MNEMONIC_JMP)!=restore) return false;
    c.ip=bad_cast;
    return rtti_throw(c,exception_object,".?AVbad_cast@std@@") &&
           rtti_fault_exit(c,owner,exception_object) &&
           rtti_search(c.image,single_search,RttiSearch::Single) &&
           rtti_search(c.image,multiple_search,RttiSearch::Multiple) &&
           rtti_search(c.image,virtual_search,RttiSearch::Virtual);
}

RuntimeCall static_rtti_runtime(const Image &image,std::uint32_t target) {
    const auto code=image.at(target,true);
    // Fixed prologue prefixes prefilter the usual non-RTTI direct calls
    // before consulting pdata or decoding a helper body.
    if (code.size()<8) return {};
    const auto push=code[0]==0x40 ? 1u : 0u;
    const bool typeid_prefix=code[push]==0x53 && code[push+1]==0x48 &&
                             code[push+2]==0x83 && code[push+3]==0xec && code[push+4]==0x40;
    const bool cast_prefix=code[0]==0x48 && code[1]==0x89 && code[2]==0x5c && code[3]==0x24 &&
                           code[4]==0x10 && code[5]==0x48 && code[6]==0x89 && code[7]==0x74;
    if (!typeid_prefix && !cast_prefix) return {};
    const auto range=image.runtime_piece(target);
    if (!range || range->entry!=target || range->begin!=target || !range->win64_unwind ||
        !xref::pe_unrelocated_metadata(image,target,range->end-target)) return {};
    unsigned remaining=Budget::static_rtti_instructions;
    const RttiCursor cursor{image,target,target,range->end,remaining};
    if (typeid_prefix && static_typeid(cursor,*range))
        return {RuntimeCall::MsvcTypeId,false,true};
    if (cast_prefix && static_cast_helper(cursor,*range))
        return {RuntimeCall::MsvcCast,false,true};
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
        if (!result) result=static_rtti_runtime(image,target);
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
    const auto static_text=call.static_rtti ? " (static RTTI helper) [possible]" : "";
    if (call.kind==RuntimeCall::MsvcTypeId) return std::string("MSVC RTTI typeid requests the object's dynamic TypeDescriptor")+static_text;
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
        (image.is_elf() ? " (if locally bound)" : static_text);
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
