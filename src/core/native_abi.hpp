#pragma once
#include <array>
#include <cstdint>
#include <span>

namespace dfa::native {
struct Image;
enum class AbiId : std::uint8_t { Unknown, Win64, SysV64 };

// Physical positions. GPR bits use gpr_number, SIMD bits use xmm_id.
// Preservation is for the low 128 vector bits only. RSP has its own
// frame relation and is never an ordinary saved register.
struct AbiDescriptor {
    static constexpr std::array<unsigned,4> win{1,2,8,9};
    static constexpr std::array<unsigned,6> sysv{7,6,2,1,8,9};
    static constexpr unsigned word=8,alignment=16;
    AbiId id=AbiId::Unknown;
    std::span<const unsigned> gprs{};
    unsigned vectors=0,shadow=0,red_zone=0;
    unsigned volatile_gpr=0xffff,volatile_xmm=0xffff;
    unsigned result_gpr=0,result_xmm=0;

    constexpr unsigned preserved_gpr() const {return 0xffffu&~(volatile_gpr|(1u<<4));}
    constexpr unsigned preserved_xmm() const {return 0xffffu&~volatile_xmm;}
    constexpr bool shared_ordinals() const {return id==AbiId::Win64;}
    constexpr int ordinal(unsigned id) const {
        for (unsigned i=0;i<gprs.size();++i) if (gprs[i]==id) return static_cast<int>(i);
        return -1;
    }
    constexpr unsigned arguments() const {
        unsigned mask=((1u<<vectors)-1u)<<16;
        for (auto reg:gprs) mask|=1u<<reg;
        return mask;
    }
    // Index zero is the first stack argument beyond any home space.
    constexpr unsigned caller_stack(unsigned i=0) const {return shadow+word*i;}
    constexpr unsigned entry_stack(unsigned i=0) const {return word+caller_stack(i);}
    constexpr bool call_frame(std::int64_t sp) const {
        return id!=AbiId::Unknown && sp<=-std::int64_t(entry_stack()) && (sp+word)%alignment==0;
    }
};

inline constexpr AbiDescriptor win64_abi{AbiId::Win64,AbiDescriptor::win,4,32,0,0xf07,0x3f,1,1};
inline constexpr AbiDescriptor sysv64_abi{AbiId::SysV64,AbiDescriptor::sysv,8,0,128,0xfc7,0xffff,5,3};
inline constexpr AbiDescriptor unknown_abi{};
constexpr const AbiDescriptor &abi_descriptor(AbiId id) {
    return id==AbiId::Win64 ? win64_abi : id==AbiId::SysV64 ? sysv64_abi : unknown_abi;
}
// This identifies a convention, not a signature or a valid code entry.
// Known nonstandard conventions must never fall through to an image default.
const AbiDescriptor &abi_at(const Image &,std::uint32_t entry);
} // namespace dfa::native
