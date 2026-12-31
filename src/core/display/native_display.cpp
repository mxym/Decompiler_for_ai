#include "native_display.hpp"

#include "../native_function.hpp"
#include "../native_xref_decode.hpp"
#include "../native_xref_indirect.hpp"
#include <algorithm>

namespace dfa::native::display {
namespace {
constexpr unsigned short_string_bytes=32;
constexpr unsigned short_data_bytes=8;
constexpr auto special_prefix=ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_REP | ZYDIS_ATTRIB_HAS_REPE |
    ZYDIS_ATTRIB_HAS_REPNE | ZYDIS_ATTRIB_HAS_BND | ZYDIS_ATTRIB_HAS_NOTRACK;

std::string decimal_or_hex(std::uint64_t value) {
    return value<1000 ? std::to_string(value) : "0x"+hex_rva(value);
}

bool bit_operation(ZydisMnemonic m) {
    return m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_TEST;
}

bool stack_delta(const FunctionOp &op) {
    return (op.ins.mnemonic==ZYDIS_MNEMONIC_ADD || op.ins.mnemonic==ZYDIS_MNEMONIC_SUB) &&
        op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[0].reg.value==ZYDIS_REGISTER_RSP;
}

bool scalar(const ZydisDecodedOperand &operand) {
    return operand.size==8 || operand.size==16 || operand.size==32 || operand.size==64;
}

bool gpr(const ZydisDecodedOperand &operand) {
    return operand.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(operand.reg.value)>=0;
}

bool source(const ZydisDecodedOperand &operand) {
    return gpr(operand) || operand.type==ZYDIS_OPERAND_TYPE_MEMORY || operand.type==ZYDIS_OPERAND_TYPE_IMMEDIATE;
}

bool same_register(const ZydisDecodedOperand &a,const ZydisDecodedOperand &b) {
    return gpr(a) && gpr(b) && a.reg.value==b.reg.value;
}

std::string ascii(std::uint64_t value,unsigned bytes) {
    if (bytes!=1 && bytes!=4 && bytes!=8) return {};
    std::string out="'";
    for (unsigned i=0;i<bytes;++i) {
        const char c=char(value>>(8*i));
        if (c<' ' || c>'~' || c=='*' || c=='/') return {};
        if (c=='\'' || c=='\\') out+='\\';
        out+=c;
    }
    return out+'\'';
}

bool is_pointer_data(const Image &image,std::uint32_t at) {
    constexpr unsigned pointer_bytes=sizeof(std::uint64_t);
    if (image.dump || (at&(pointer_bytes-1)) ||
        (image.is_elf() ? image.pe.machine!=62 : image.symbols || !image.pe.pe64 || image.pe.machine!=0x8664))
        return false;

    xref::FilePointers slots(image);
    if (!slots.mapped(at)) return false;
    if (image.is_elf() && elf_relative_pointer(image,at)) return true;

    // A single file word can coincidentally spell a mapped address. Look
    // for another independently mapped slot within the same data region.
    const auto adjacent=[&](std::uint32_t first) {
        return image.readonly_section(first,2*pointer_bytes)!=nullptr;
    };
    return (adjacent(at) && slots.mapped(at+pointer_bytes)) ||
           (at>=pointer_bytes && adjacent(at-pointer_bytes) && slots.mapped(at-pointer_bytes));
}

std::string data_preview(const Image &image,std::uint32_t at,const ZydisDecodedOperand &operand,bool address) {
    if (auto text=image.literal(at);!text.empty() &&
        // Each byte of the pointer can use at most two escaped characters.
        (text.size()>2*sizeof(std::uint64_t)+3 || !is_pointer_data(image,at))) {
        if (text.size()>short_string_bytes) {
            auto end=short_string_bytes-4;
            while (end && (static_cast<unsigned char>(text[end])&0xc0u)==0x80u) --end;
            while (end && text[end-1]=='\\') --end;
            text.resize(end);
            text+="...\"";
        }
        return text;
    }
    if (const auto data=debug::label(image,at,false,96);!data.empty()) return "data "+data;
    const auto data_section=[](std::string_view name) {return name==".data" || name==".rdata" || name==".rodata";};
    std::string_view name;
    std::size_t available=0;
    if (image.is_elf()) {
        for (const auto &section:image.symbols->sections) {
            if (at<section.rva || at-section.rva>=section.size || !data_section(section.name)) continue;
            name=section.name;
            available=section.size-(at-section.rva);
            break;
        }
    } else for (const auto &section:image.pe.sections) {
        if (at<section.rva || at-section.rva>=section.virtual_bytes() || !data_section(section.name)) continue;
        name=section.name;
        available=section.virtual_bytes()-(at-section.rva);
        break;
    }
    if (!available) return {};
    const auto bytes=image.physical_at(at);
    const auto n=std::min({bytes.size(),available,
                          std::size_t(address ? short_data_bytes : operand.size/8u),std::size_t(short_data_bytes)});
    if (!n) return {};
    auto text=std::string(name)+" file:";
    static constexpr char digits[]="0123456789abcdef";
    for (const auto byte:bytes.first(n)) {
        text+=digits[byte>>4];
        text+=digits[byte&15];
    }
    return text;
}
}

std::string unsigned_hex(std::uint64_t value,unsigned bits) {
    if (bits && bits<64) value&=(std::uint64_t{1}<<bits)-1;
    return "0x"+hex_rva(value);
}

std::string hex_offset(std::int64_t displacement,bool have_base) {
    if (!displacement && have_base) return {};
    auto magnitude=static_cast<std::uint64_t>(displacement);
    if (displacement<0) return "-$"+hex_rva(0-magnitude);
    return (have_base ? "+$" : "$")+hex_rva(magnitude);
}

std::string immediate(const FunctionOp &op,const ZydisDecodedOperand &value) {
    const auto raw=value.imm.value.u;
    if (value.imm.is_relative) return decimal_or_hex(raw);
    const auto mnemonic=op.ins.mnemonic;
    const auto bits=op.ins.operand_count_visible>1 ? op.ops[0].size : value.size;
    if (bit_operation(mnemonic)) return unsigned_hex(raw,bits);
    if (stack_delta(op)) {
        if (value.imm.is_signed && value.imm.value.s<0) return "-$"+hex_rva(0-raw);
        return "$"+hex_rva(raw);
    }
    if (value.imm.is_signed && value.imm.value.s<0) {
        if (value.imm.value.s<=-1000 && (mnemonic==ZYDIS_MNEMONIC_MOV || mnemonic==ZYDIS_MNEMONIC_ADD ||
                                         mnemonic==ZYDIS_MNEMONIC_SUB || mnemonic==ZYDIS_MNEMONIC_CMP))
            return unsigned_hex(raw,bits);
        if (bits==8 && mnemonic==ZYDIS_MNEMONIC_MOV) return unsigned_hex(raw,bits);
        return "-"+decimal_or_hex(0-raw);
    }
    if (mnemonic==ZYDIS_MNEMONIC_MOV && bits==8 && raw>127) return unsigned_hex(raw,bits);
    return decimal_or_hex(raw);
}

bool liftable_scalar(const FunctionOp &op) {
    const auto &ins=op.ins;
    if (!ins.operand_count_visible || (ins.attributes&special_prefix)) return false;
    const auto &dst=op.ops[0];
    if (!scalar(dst) || !(gpr(dst) || dst.type==ZYDIS_OPERAND_TYPE_MEMORY)) return false;
    const auto &src=op.ops[1];
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB:
        // Existing rendering handles updates until a live flag needs an explicit result.
        return ins.operand_count_visible==2 && op.live_flags_after && !op.tests_result && source(src);
    case ZYDIS_MNEMONIC_XOR:
        return ins.operand_count_visible==2 && op.live_flags_after && !op.tests_result && same_register(dst,src);
    case ZYDIS_MNEMONIC_CMOVL:
        return ins.operand_count_visible==2 && gpr(dst) && (gpr(src) || src.type==ZYDIS_OPERAND_TYPE_MEMORY);
    case ZYDIS_MNEMONIC_SETNZ:
        return ins.operand_count_visible==1 && dst.size==8;
    case ZYDIS_MNEMONIC_BSWAP:
        return ins.operand_count_visible==1 && gpr(dst) && dst.size>=32;
    case ZYDIS_MNEMONIC_ROL: case ZYDIS_MNEMONIC_ROR:
        return ins.operand_count_visible==2 && (gpr(src) || src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE);
    case ZYDIS_MNEMONIC_SHLD: case ZYDIS_MNEMONIC_SHRD:
        return ins.operand_count_visible==3 && gpr(src) && dst.size>=32;
    default:
        return false;
    }
}

std::string scalar_statement(const FunctionOp &op,bool compact,const std::function<std::string(unsigned)> &operand) {
    const char *assign=compact ? "=" : " = ";
    const char *comma=compact ? "," : ", ";
    const char *end=compact ? "" : ";";
    const auto dst=operand(0);
    const auto width=std::to_string(op.ops[0].size);
    // A physical GPR spells out both the width and the overwritten
    // destination. Keep the typed form for memory and named operands.
    if (!compact && gpr(op.ops[0]) && !op.names && !op.object_inputs[0] && !op.object_inputs[1] &&
        (op.ins.mnemonic==ZYDIS_MNEMONIC_ADD || op.ins.mnemonic==ZYDIS_MNEMONIC_SUB ||
         op.ins.mnemonic==ZYDIS_MNEMONIC_XOR)) {
        const auto name=std::string(ZydisMnemonicGetString(op.ins.mnemonic));
        return dst+",flags="+name+"("+dst+","+operand(1)+");";
    }
    switch (op.ins.mnemonic) {
    case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB:
        return "("+dst+comma+"flags)"+assign+(op.ins.mnemonic==ZYDIS_MNEMONIC_ADD ? "add_flags" : "sub_flags")+
            width+"("+dst+comma+operand(1)+")"+end;
    case ZYDIS_MNEMONIC_XOR:
        return "("+dst+comma+"flags)"+assign+"xor_flags"+width+"("+dst+comma+dst+")"+end;
    case ZYDIS_MNEMONIC_CMOVL:
        // A memory source is loaded even when the condition is false. Keep
        // it as a function argument, not on the lazy arm of a conditional.
        return dst+assign+"select(SF != OF"+comma+operand(1)+comma+dst+")"+end;
    case ZYDIS_MNEMONIC_SETNZ:
        return dst+assign+"u8(!ZF)"+end;
    case ZYDIS_MNEMONIC_BSWAP:
        return dst+assign+"bswap"+width+"("+dst+")"+end;
    default:
        break;
    }
    const auto m=op.ins.mnemonic;
    const bool funnel=m==ZYDIS_MNEMONIC_SHLD || m==ZYDIS_MNEMONIC_SHRD;
    const char *name=m==ZYDIS_MNEMONIC_ROL ? "rotl" : m==ZYDIS_MNEMONIC_ROR ? "rotr" :
                     m==ZYDIS_MNEMONIC_SHLD ? "shld" : "shrd";
    auto args=dst+comma+operand(1);
    if (funnel) args+=std::string(comma)+operand(2);
    if (op.live_flags_after) return "("+dst+comma+"flags)"+assign+name+"_flags"+width+"("+args+comma+"flags)"+end;
    return dst+assign+name+width+"("+args+")"+end;
}

bool pure_register_self_move(const FunctionOp &op) {
    return op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && op.ins.operand_count_visible==2 &&
        !(op.ins.attributes&special_prefix) && op.ops[0].size!=32 && same_register(op.ops[0],op.ops[1]);
}

bool memory_copy_to_self(const FunctionOp &load,const FunctionOp &store) {
    if (load.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || store.ins.mnemonic!=ZYDIS_MNEMONIC_MOV ||
        load.ins.operand_count_visible!=2 || store.ins.operand_count_visible!=2 ||
        load.ins.address_width!=store.ins.address_width || !same_register(load.ops[0],store.ops[1])) return false;
    const auto &a=load.ops[1],&b=store.ops[0];
    // Leave the two operations visible. The store is still observable,
    // despite the loaded value being written back to the same cell.
    return a.type==ZYDIS_OPERAND_TYPE_MEMORY && b.type==ZYDIS_OPERAND_TYPE_MEMORY && a.size==b.size &&
        a.mem.base!=ZYDIS_REGISTER_RIP && a.mem.base!=ZYDIS_REGISTER_EIP && a.mem.type==b.mem.type &&
        a.mem.segment==b.mem.segment && a.mem.base==b.mem.base && a.mem.index==b.mem.index &&
        a.mem.scale==b.mem.scale && a.mem.disp.value==b.mem.disp.value;
}

std::string operand_preview(const Image &image,std::uint32_t ip,const FunctionOp &op) {
    for (unsigned i=0;i<op.ins.operand_count_visible;++i) {
        const auto &operand=op.ops[i];
        const bool address=op.ins.mnemonic==ZYDIS_MNEMONIC_LEA;
        if (op.ins.meta.category==ZYDIS_CATEGORY_CALL || op.ins.meta.category==ZYDIS_CATEGORY_COND_BR ||
            op.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR || op.ins.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
        if ((address || (operand.actions&ZYDIS_OPERAND_ACTION_MASK_READ))) {
            if (const auto at=xref::static_address(image,ip,op.ins,operand)) {
                if (auto text=data_preview(image,*at,operand,address);!text.empty()) return text;
            }
        }
        if (operand.type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
            (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV || op.ins.mnemonic==ZYDIS_MNEMONIC_CMP)) {
            if (auto text=ascii(operand.imm.value.u,op.ops[0].size/8u);!text.empty()) return text;
        }
    }
    return {};
}
}
