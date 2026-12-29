#pragma once
#include "Zydis.h"
#include <cstdint>
#include <string_view>

namespace dfa::native {
struct Image;
bool win64_frame_data(const ZydisDecodedInstruction &);
// Bits 0..15 denote untouched GPRs and 16..31 XMM low halves.
// Writes at the call are confined to the callee frame, its homes
// and disjoint fixed image data. Zero means unproved.
unsigned win64_private_call_mask(const Image &image,std::uint32_t ip,unsigned &work);
// XMM6..15, by physical register number. This supplies a precision fact
// only, after checking writes, saves and normal exits of a direct target.
unsigned win64_restored_scalars(const Image &image,std::uint32_t target,unsigned &work);

// One spelling of a PE import can have different contracts in different
// DLLs. Match the whole provider, ignoring case only in its file name.
inline bool pe_module_is(std::string_view name,std::string_view lower) {
    if (name.size()!=lower.size()) return false;
    for (std::size_t i=0;i<name.size();++i) {
        const auto c=name[i];
        if ((c>='A' && c<='Z' ? c+'a'-'A' : c)!=lower[i]) return false;
    }
    return true;
}

inline bool pe_vcruntime(std::string_view dll) {
    return pe_module_is(dll,"vcruntime140.dll") || pe_module_is(dll,"vcruntime140d.dll") ||
           pe_module_is(dll,"vcruntime140_1.dll") || pe_module_is(dll,"vcruntime140_1d.dll");
}

inline bool pe_cxx_throw(std::string_view linkage) {
    const auto split=linkage.find('!');
    if (split==linkage.npos || linkage.substr(split+1)!="_CxxThrowException") return false;
    const auto dll=linkage.substr(0,split);
    return pe_vcruntime(dll) || pe_module_is(dll,"msvcrt.dll");
}

enum class PeRuntime { Other, Libstdcpp, Libcxx, Libgcc, Libunwind };
inline PeRuntime pe_runtime(std::string_view dll) {
    if (pe_module_is(dll,"libstdc++-6.dll")) return PeRuntime::Libstdcpp;
    if (pe_module_is(dll,"libc++.dll") || pe_module_is(dll,"libc++abi.dll")) return PeRuntime::Libcxx;
    if (pe_module_is(dll,"libgcc_s_seh-1.dll")) return PeRuntime::Libgcc;
    if (pe_module_is(dll,"libunwind.dll")) return PeRuntime::Libunwind;
    return PeRuntime::Other;
}
inline bool pe_cxx_abi(PeRuntime runtime) {
    return runtime==PeRuntime::Libstdcpp || runtime==PeRuntime::Libcxx;
}
inline bool pe_unwinder(PeRuntime runtime) {
    return runtime==PeRuntime::Libgcc || runtime==PeRuntime::Libunwind;
}

inline bool pe_cxx_terminates(PeRuntime runtime,std::string_view symbol) {
    return (pe_cxx_abi(runtime) && symbol=="_ZSt9terminatev") ||
           (runtime==PeRuntime::Libstdcpp && symbol=="__cxa_call_terminate");
}

inline std::string_view pe_exception_symbol(std::string_view linkage) {
    const auto split=linkage.find('!');
    if (split==linkage.npos) return {};
    const auto runtime=pe_runtime(linkage.substr(0,split));
    const auto symbol=linkage.substr(split+1);
    if (pe_cxx_abi(runtime) && (symbol.starts_with("__cxa_") || symbol=="_ZSt9terminatev")) return symbol;
    if (pe_unwinder(runtime) && symbol=="_Unwind_Resume") return symbol;
    return {};
}
}
