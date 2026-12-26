#pragma once

#include "native_decode.hpp"
#include "native_image.hpp"
#include <type_traits>

namespace dfa::native {

// A direct Win64 helper may initialize one or more pointer-sized outputs.
// Describe the stores in order, in terms of *its* incoming arguments. It is
// the caller's job to prove the actual addresses, bounds and source values.
struct WinSlotWrites {
    static constexpr ZydisRegister arguments[]={
        ZYDIS_REGISTER_RCX,ZYDIS_REGISTER_RDX,ZYDIS_REGISTER_R8,ZYDIS_REGISTER_R9
    };
    struct Store {
        std::int32_t offset;
        std::uint8_t base,source,bytes; // 1-based input IDs, 0 = unknown value
    };
    std::array<Store,8> stores{};
    unsigned count=0;

    // For an address returned in RAX, apply member before a pointer
    // load and offset afterwards. Without a load only offset applies.
    struct Address {
        unsigned input=0;
        std::int32_t offset=0,member=0;
        std::uint32_t load=0;
        Address(unsigned id=0) : input(id) {}
        explicit operator bool() const { return input!=0; }
        Address shifted(std::int64_t displacement) const {
            const auto delta=offset+displacement;
            if (!input || delta<INT32_MIN || delta>INT32_MAX) return {};
            auto result=*this;
            result.offset=static_cast<std::int32_t>(delta);
            return result;
        }
    };
    static WinSlotWrites inspect(const Image &image,std::uint32_t target) {
        return walk<false>(image,target);
    }
    static Address returned(const Image &image,std::uint32_t target) {
        return walk<true>(image,target);
    }

private:
    // Only complete, straight-line, returning copies qualify. A helper may
    // spill its own inputs before copying them. Never consult the image for
    // a data value, and never transfer a partial copy as a pointer.
    template<bool Getter>
    static std::conditional_t<Getter,Address,WinSlotWrites> walk(const Image &image,std::uint32_t target) {
        if (image.go_code(target) || image.vectorcall_entry(target)) return {};
        const auto owner=image.runtime_piece(target);
        if (owner && (owner->begin!=target || owner->entry!=target)) return {};
        if constexpr (Getter) if (owner && !owner->win64_unwind) return {};
        const auto data=image.at(target,true);
        const auto limit=std::min<std::size_t>(data.size(),160);
        const auto size=owner ? std::min<std::size_t>(limit,owner->end-target) : image.inferred_length(target,limit);
        if (!size || !image.contiguous_code(target,size)) return {};

        using I64=std::int64_t;
        constexpr I64 absent=INT64_MIN;
        I64 sp=0,bp=absent,saved_bp=absent,allocation=0;
        bool teardown=false;
        using Value=std::conditional_t<Getter,Address,std::uint8_t>;
        std::array<Value,16> regs{};
        for (std::uint8_t i=0;i<4;++i) regs[gpr_number(arguments[i])]=i+1;
        struct Copy { I64 at; Value input; };
        std::array<Copy,8> copies{};
        WinSlotWrites result{};
        unsigned pc=0;
        for (unsigned step=0;step<32 && pc<size;++step) {
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
            if (!intel_decoder().read(data.subspan(pc,size-pc),ins,ops)) return {};
            pc+=ins.length;
            const auto m=ins.mnemonic;
            if (m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_ENDBR64) continue;
            if (m==ZYDIS_MNEMONIC_RET && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
                !ins.operand_count_visible && ins.operand_width==64 && !sp && saved_bp==absent) {
                if constexpr (Getter) return regs[0];
                else return result;
            }
            const auto &dst=ops[0],&src=ops[1];
            if (ins.operand_count_visible==1 && dst.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                dst.reg.value==ZYDIS_REGISTER_RBP && ins.operand_width==64) {
                if (m==ZYDIS_MNEMONIC_PUSH && !teardown && sp==0 && saved_bp==absent) {
                    saved_bp=sp=-8;
                    continue;
                }
                if (m==ZYDIS_MNEMONIC_POP && sp==saved_bp) {
                    sp=0;
                    saved_bp=bp=absent;
                    teardown=true;
                    continue;
                }
            }
            if (teardown || ins.operand_count_visible!=2) return {};
            const bool reg=dst.type==ZYDIS_OPERAND_TYPE_REGISTER;
            if (reg && dst.reg.value==ZYDIS_REGISTER_RSP && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB)) {
                const auto bytes=src.imm.value.s;
                if (bytes<=0 || bytes>4096 || bytes%8) return {};
                if (m==ZYDIS_MNEMONIC_SUB && !allocation) {
                    allocation=bytes;
                    sp-=bytes;
                } else if (m==ZYDIS_MNEMONIC_ADD && allocation==bytes) {
                    sp+=bytes;
                    teardown=true;
                } else return {};
                continue;
            }
            if (reg && dst.reg.value==ZYDIS_REGISTER_RBP && saved_bp!=absent && bp==absent) {
                if (m==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    src.reg.value==ZYDIS_REGISTER_RSP) bp=sp;
                else if (m==ZYDIS_MNEMONIC_LEA && ins.address_width==64 &&
                         src.type==ZYDIS_OPERAND_TYPE_MEMORY && src.mem.base==ZYDIS_REGISTER_RSP &&
                         src.mem.index==ZYDIS_REGISTER_NONE) bp=sp+src.mem.disp.value;
                else return {};
                continue;
            }
            if constexpr (Getter) if (reg && dst.size==64 &&
                    (m==ZYDIS_MNEMONIC_LEA || m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB)) {
                const auto r=gpr_number(dst.reg.value);
                if (r<0 || dst.reg.value==ZYDIS_REGISTER_RSP || win64_nonvolatile_gpr(dst.reg.value)) return {};
                if (m==ZYDIS_MNEMONIC_LEA) {
                    if (ins.address_width!=64 || src.type!=ZYDIS_OPERAND_TYPE_MEMORY ||
                        src.mem.index!=ZYDIS_REGISTER_NONE) return {};
                    const auto base=gpr_number(src.mem.base);
                    if (base<0) return {};
                    regs[r]=regs[base].shifted(src.mem.disp.value);
                } else {
                    if (src.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return {};
                    const auto delta=I64(static_cast<std::int32_t>(src.imm.value.u));
                    regs[r]=regs[r].shifted(m==ZYDIS_MNEMONIC_ADD ? delta : -delta);
                }
                continue;
            }
            if (m!=ZYDIS_MNEMONIC_MOV || (dst.size!=8 && dst.size!=16 && dst.size!=32 && dst.size!=64))
                return {};
            const auto bytes=static_cast<std::uint8_t>(dst.size/8);
            const auto local=[&](const ZydisDecodedOperand &v) {
                if (!frame_slot(v,ins.address_width)) return absent;
                const auto base=v.mem.base==ZYDIS_REGISTER_RSP ? sp : bp;
                if (base==absent) return absent;
                const auto at=base+v.mem.disp.value;
                if ((at>=sp && at+bytes<=(saved_bp==absent ? 0 : saved_bp)) ||
                    (at>=8 && at+bytes<=40)) return at;
                return absent;
            };
            Value value{};
            if (src.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const auto id=gpr_number(src.reg.value);
                if (id<0 || src.size!=dst.size || id==gpr_number(ZYDIS_REGISTER_RSP) ||
                    id==gpr_number(ZYDIS_REGISTER_RBP)) return {};
                if (bytes==8) value=regs[id];
            } else if (src.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                const auto at=local(src);
                if (!reg) return {};
                if (at!=absent) {
                    if (bytes==8) for (const auto &copy:copies) if (copy.input && copy.at==at) value=copy.input;
                } else if constexpr (Getter) {
                    if (bytes!=8 || ins.address_width!=64 || src.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
                        src.mem.index!=ZYDIS_REGISTER_NONE ||
                        (src.mem.segment!=ZYDIS_REGISTER_DS && src.mem.segment!=ZYDIS_REGISTER_SS)) return {};
                    if (frame_slot(src,ins.address_width)) {
                        const auto base=src.mem.base==ZYDIS_REGISTER_RSP ? sp : bp;
                        if (base==absent) return {};
                        const auto slot=base+src.mem.disp.value;
                        if (slot<40 || slot>512 || slot%8) return {};
                        value=static_cast<unsigned>(slot/8);
                    } else {
                        const auto base=gpr_number(src.mem.base);
                        if (base<0 || regs[base].load) return {};
                        value=regs[base].shifted(src.mem.disp.value);
                        if (!value) return {};
                        value.member=value.offset;
                        value.offset=0;
                        value.load=target+pc-ins.length;
                    }
                } else return {};
            } else if (src.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return {};
            if (reg) {
                const auto r=enclosing64(dst.reg.value);
                if (gpr_number(r)<0 || r==ZYDIS_REGISTER_RSP || win64_nonvolatile_gpr(r)) return {};
                regs[gpr_number(r)]=value;
                continue;
            }
            if (dst.type!=ZYDIS_OPERAND_TYPE_MEMORY || ins.address_width!=64 ||
                dst.mem.type!=ZYDIS_MEMOP_TYPE_MEM || dst.mem.index!=ZYDIS_REGISTER_NONE ||
                (dst.mem.segment!=ZYDIS_REGISTER_DS && dst.mem.segment!=ZYDIS_REGISTER_SS)) return {};
            if (const auto at=local(dst);at!=absent) {
                for (auto &copy:copies) if (copy.at<at+bytes && at<copy.at+8) copy.input=0;
                if (value) {
                    const auto free=std::ranges::find_if(copies,[](const Copy &copy){return !copy.input;});
                    if (free==copies.end()) return {};
                    *free={at,value};
                }
                continue;
            }
            if constexpr (Getter) return {};
            else {
                const auto id=gpr_number(dst.mem.base);
                if (id<0 || !regs[id] || result.count==result.stores.size() ||
                    dst.mem.disp.value<INT32_MIN || dst.mem.disp.value>INT32_MAX) return {};
                result.stores[result.count++]={static_cast<std::int32_t>(dst.mem.disp.value),regs[id],value,bytes};
            }
        }
        return {};
    }
};

} // namespace dfa::native
