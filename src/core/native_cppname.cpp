#include "native_function.hpp"
#include "native_decode.hpp"
#include "demangle.hpp"
#include <array>

namespace dfa::native {
namespace {
using View=std::string_view;

// Read only the scoped name at the front of a conventional x64 MSVC
// function symbol. A name component must be explicit. Back references,
// local scopes, templates, conversion operators and adjustor thunks need
// type context and retain the decorated name.
std::string microsoft_function(View raw) {
    if (raw.size()<8 || raw.size()>256 || !raw.starts_with('?') || raw.back()!='Z') return {};
    raw.remove_prefix(1);
    char special=0;
    if (raw.starts_with('?')) {
        special=raw[1];
        raw.remove_prefix(2);
    }
    const auto stop=raw.find("@@");
    if (!stop || stop==raw.npos) return {};
    auto type=raw.substr(stop+2);
    if (type.size()<5 || !(type.ends_with("@Z") || type.ends_with("XZ") || type.ends_with("ZZ"))) return {};
    // Non-static methods carry the pointer width and this qualifiers.
    const bool method=View("AEIMQU").find(type.front())!=View::npos;
    if (method) {
        if (type.size()<7 || type[1]!='E' || type[2]<'A' || type[2]>'D') return {};
        type.remove_prefix(3);
    } else if (View("CKSY").find(type.front())!=View::npos) type.remove_prefix(1);
    else return {};
    if (type.front()!='A' || type.find_first_of(".-+")!=View::npos) return {};
    const bool lifetime=special=='0' || special=='1';
    if ((lifetime && !method) || lifetime!=(type[1]=='@')) return {};

    View path=raw.substr(0,stop);
    std::array<View,16> names;
    unsigned count=0;
    while (!path.empty()) {
        const auto end=path.find('@');
        const auto atom=path.substr(0,end);
        if (atom.empty() || count==names.size() || (atom.front()>='0' && atom.front()<='9') ||
            atom.find_first_not_of("_abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789")!=atom.npos)
            return {};
        names[count++]=atom;
        if (end==path.npos) break;
        path.remove_prefix(end+1);
    }
    if (!special && method && count<2) return {};
    std::string result;
    while (count) {
        if (!result.empty()) result+="::";
        result+=names[--count];
    }
    if (!special) return result;
    result+="::";
    if (lifetime) {
        if (special=='1') result+='~';
        result+=names[0];
        return result;
    }
    static constexpr View symbols[]={
        " new"," delete","=",">>","<<","!","==","!=",
        "[]","","->","*","++","--","-","+","&","->*","/","%","<","<=",">",">=",
        ",","()","~","^","|","&&","||","*=","+=","-="
    };
    constexpr View codes="23456789ABCDEFGHIJKLMNOPQRSTUVWXYZ";
    static_assert(codes.size()==std::size(symbols));
    const auto index=codes.find(special);
    if (index==View::npos || symbols[index].empty()) return {};
    result.append("operator").append(symbols[index]);
    return result;
}

// The input is the terminated suffix of a checked symbol. The abbreviated
// name is for display only. No signature or overload is inferred from it.
std::string cpp_function(const Image &image,const char *input) {
    if (!image.symbols && *input=='?') return microsoft_function(input);
    if (image.is_macho() && std::string_view(input).starts_with("__Z")) ++input;
    const std::string_view raw(input);
    // Keep version tags, compiler clones, special names and thunks exact.
    if (raw.size()<4 || raw.size()>256 || !raw.starts_with("_Z") ||
        raw[2]=='G' || raw[2]=='T' || raw[2]=='Z' || raw.find_first_of(".@$")!=raw.npos) return {};
    char out[192]{};
    if (!itanium::Demangle(input,out,sizeof(out))) return {};
    std::string_view name(out);
    if (!name.ends_with("()") || name.find('?')!=name.npos) return {};
    name.remove_suffix(2);
    // Mark elided template arguments explicitly. Keep the ABI namespace.
    std::string result;
    for (;;) {
        const auto i=name.find("<>");
        if (i==name.npos) break;
        result.append(name.substr(0,i)).append("<...>");
        name.remove_prefix(i+2);
    }
    result.append(name);
    return result;
}
} // namespace

std::string Image::compact_callee(std::uint32_t target,bool repeated) const {
    if (project) if (auto label=project->label(target);!label.empty()) return std::string(label);
    auto name=export_label(target,256);
    if (!name.empty()) {
        if (auto fn=cpp_function(*this,name.c_str());!fn.empty())
            return "+0x"+hex_rva(target)+" -> "+fn;
        if (name.size()<=96) return name;
    }
    auto where="+0x"+hex_rva(target);
    name=import_thunk_name(*this,target);
    if (name.empty()) return where;
    // Preserve the RVA even if two DLLs export the same spelling. Keep
    // the full module on the first call and for ordinal-only imports.
    const auto sep=name.find('!');
    const auto begin=sep!=name.npos ? sep+1 : name.starts_with("got:") ? 4u : 0u;
    if (auto fn=cpp_function(*this,name.c_str()+begin);!fn.empty()) {
        name.resize(begin);
        name+=fn;
    }
    if (repeated && sep!=name.npos && begin<name.size() && name[begin]!='#')
        name.erase(0,begin);
    return where+" -> "+name;
}
} // namespace dfa::native
