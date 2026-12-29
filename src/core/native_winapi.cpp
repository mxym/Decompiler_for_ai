#include "native_winapi.hpp"
#include "native_pe_runtime.hpp"
#include <algorithm>
#include <bit>
#include <span>

namespace dfa::native {
namespace {
struct Contract {
    std::string_view name;
    std::uint32_t code;
};
#include "native_winapi.inc"

std::span<const Contract> provider(std::string_view dll) {
    if (pe_module_is(dll,"kernel32.dll")) return kernel32_inputs;
    if (pe_module_is(dll,"user32.dll")) return user32_inputs;
    if (pe_module_is(dll,"gdi32.dll")) return gdi32_inputs;
    if (pe_module_is(dll,"advapi32.dll")) return advapi32_inputs;
    return {};
}
} // namespace

CallInputs win64_header_inputs(std::string_view linkage,unsigned outgoing_slots) {
    const auto split=linkage.find('!');
    if (split==linkage.npos) return {};
    const auto table=provider(linkage.substr(0,split));
    if (table.empty()) return {};
    const auto name=linkage.substr(split+1);
    const auto it=std::ranges::lower_bound(table,name,{},&Contract::name);
    if (it==table.end() || it->name!=name) return {};
    const unsigned count=std::bit_width(it->code)-1;
    CallInputs in;
    in.count=std::min(count,4u);
    const auto extra=count-in.count;
    if (extra>outgoing_slots || extra>in.stack.size()) return {};
    for (unsigned i=0;i<count;++i) {
        const auto width=(it->code&(1u<<(count-i-1))) ? 64u : 32u;
        if (i<4) in.bits[i]=width;
        else in.stack[i-4]=static_cast<std::uint8_t>(width);
    }
    in.resolved=in.encoded=true;
    return in;
}

CallInputs win64_import_bank(std::string_view linkage) {
    auto in=fixed_win64_import_inputs(linkage);
    if (!in.resolved) in=win64_header_inputs(linkage,0);
    if (!in.encoded || in.vectors || in.stack[0] || in.count>4) return {};
    return in;
}
} // namespace dfa::native
