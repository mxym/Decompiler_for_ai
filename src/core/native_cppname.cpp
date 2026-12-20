#include "native_function.hpp"
#include "native_call_inputs.hpp"
#include "native_decode.hpp"
#include "demangle.hpp"
#include <algorithm>
#include <array>
#include <charconv>
#include <optional>

namespace dfa::native {
namespace {
using View=std::string_view;
using Hint=DebugTypes::ReturnHint;

bool explicit_name(View atom) {
    return !atom.empty() && !(atom.front()>='0' && atom.front()<='9') &&
           atom.find_first_not_of("_abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789")==atom.npos;
}

struct MsFunction {
    std::array<View,16> names;
    unsigned count=0,templates=0;
    char special=0;
    char convention=0;
    bool global=false,method=false;
    View signature;
};

// For display only, traverse a bounded set of MSVC template arguments.
// Do not print their types. Each nested class consumes its own qualified
// name, so the first "@@" need not end the enclosing function name.
struct TemplatePath {
    View rest;
    MsFunction &fn;
    unsigned budget=64;

    bool argument(unsigned depth) {
        if (!budget || rest.empty()) return false;
        --budget;
        const auto code=rest.front();
        rest.remove_prefix(1);
        if (View("CDEFGHIJKMNOX").find(code)!=View::npos) return true;
        if (code=='_' && !rest.empty() && View("JKNQSUW").find(rest.front())!=View::npos) {
            rest.remove_prefix(1);
            return true;
        }
        if (code=='$' && rest.size()>=2 && rest[0]=='0' && rest[1]>='0' && rest[1]<='9') {
            rest.remove_prefix(2); // small unsigned integral constant
            return true;
        }
        if (code=='W' && rest.starts_with('4')) rest.remove_prefix(1);
        else if (code!='U' && code!='V' && code!='T') return false;
        return path(depth+1);
    }

    bool path(unsigned depth=0) {
        if (depth>4 || rest.empty() || rest.front()=='@') return false;
        while (!rest.empty() && rest.front()!='@') {
            if (!budget) return false;
            --budget;
            const bool templated=rest.starts_with("?$");
            if (templated) rest.remove_prefix(2);
            const auto end=rest.find('@');
            if (end==View::npos || !explicit_name(rest.substr(0,end))) return false;
            if (!depth) {
                if (fn.count==fn.names.size()) return false;
                if (templated) fn.templates|=1u<<fn.count;
                fn.names[fn.count++]=rest.substr(0,end);
            }
            rest.remove_prefix(end+1);
            if (!templated) continue;
            if (rest.empty() || rest.front()=='@') return false;
            while (!rest.empty() && rest.front()!='@') if (!argument(depth)) return false;
            if (rest.empty()) return false;
            rest.remove_prefix(1);
        }
        if (rest.empty()) return false;
        rest.remove_prefix(1);
        return true;
    }
};

// Read only the scoped name at the front of a conventional x64 MSVC
// function symbol. A name component must be explicit. Back references,
// local scopes, conversion operators and adjustor thunks stay decorated.
std::optional<MsFunction> ms_function(View raw,bool display=false,bool inputs=false) {
    if (raw.size()<8 || raw.size()>(display ? 1024u : 256u) || !raw.starts_with('?') || raw.back()!='Z') return {};
    raw.remove_prefix(1);
    char special=0;
    if (raw.starts_with('?') && !(display && raw.starts_with("?$"))) {
        special=raw[1];
        raw.remove_prefix(2);
    }
    const auto stop=raw.find("@@");
    if (!stop || stop==raw.npos) return {};
    MsFunction fn;
    auto type=raw.substr(stop+2);
    if (display && raw.find("?$")<stop) {
        TemplatePath path{raw,fn};
        if (!path.path()) return {};
        type=path.rest;
    } else {
        auto path=raw.substr(0,stop);
        while (!path.empty()) {
            const auto end=path.find('@');
            const auto atom=path.substr(0,end);
            if (fn.count==fn.names.size() || !explicit_name(atom)) return {};
            fn.names[fn.count++]=atom;
            if (end==path.npos) break;
            path.remove_prefix(end+1);
        }
    }
    if (type.size()<5 || !(type.ends_with("@Z") || type.ends_with("XZ") || type.ends_with("ZZ"))) return {};
    fn.global=type.front()=='Y';
    // Non-static methods carry the pointer width and this qualifiers.
    fn.method=View("AEIMQU").find(type.front())!=View::npos;
    if (fn.method) {
        if (type.size()<7 || type[1]!='E' || type[2]<'A' || type[2]>'D') return {};
        type.remove_prefix(3);
    } else if (View("CKSY").find(type.front())!=View::npos) type.remove_prefix(1);
    else return {};
    fn.convention=type.front();
    if ((!inputs && fn.convention!='A') || type.find_first_of(".-+")!=View::npos) return {};
    const bool lifetime=special=='0' || special=='1';
    if ((lifetime && !fn.method) || lifetime!=(type[1]=='@')) return {};

    fn.special=special;
    fn.signature=type.substr(1);
    if (!special && fn.method && fn.count<2) return {};
    return fn;
}

std::string microsoft_function(View raw) {
    const auto fn=ms_function(raw,true);
    if (!fn) return {};
    const auto &names=fn->names;
    auto count=fn->count;
    const auto special=fn->special;
    std::string result;
    while (count) {
        if (!result.empty()) result+="::";
        result+=names[--count];
        if (fn->templates&(1u<<count)) result+="<...>";
    }
    if (!special) return result;
    result+="::";
    if (special=='0' || special=='1') {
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

// Only a complete, ordinary x64 encoding can describe a return. Validate
// the arguments as syntax, without deriving slots or a callable prototype.
struct MsTypes {
    using Kind=Hint::Kind;
    View tail;
    std::array<View,10> names{};
    unsigned count=0;

    void remember(View atom) {
        if (count<names.size() && std::find(names.begin(),names.begin()+count,atom)==names.begin()+count)
            names[count++]=atom;
    }

    bool record_name() {
        for (unsigned n=0;!tail.empty();++n) {
            const char c=tail.front();
            if (c=='@') {
                tail.remove_prefix(1);
                return n!=0;
            }
            if (n==16) return false;
            if (c>='0' && c<='9') {
                if (unsigned(c-'0')>=count) return false;
                tail.remove_prefix(1);
            } else {
                const auto end=tail.find('@');
                if (end==tail.npos || !explicit_name(tail.substr(0,end))) return false;
                remember(tail.substr(0,end));
                tail.remove_prefix(end+1);
            }
        }
        return false;
    }

    bool type(Hint *result=nullptr,bool integer_abi=false) {
        // Only a plain pointer or an lvalue reference with an explicit
        // 64-bit pointee address. Reject member and function pointers.
        unsigned depth=0;
        const bool reference=tail.starts_with('A');
        while (tail.size()>=3 && View("APQRS").find(tail[0])!=View::npos &&
               tail[1]=='E' && tail[2]>='A' && tail[2]<='D') {
            if (depth==8 || (depth && tail.front()=='A')) return false;
            ++depth;
            tail.remove_prefix(3);
        }
        if (tail.empty()) return false;
        if (depth && result) *result={reference ? Kind::Reference : Kind::Pointer,64};
        const auto token=tail.substr(0,tail.starts_with('_') || tail.starts_with("W4") ? 2 : 1);
        tail.remove_prefix(token.size());
        if (token=="U" || token=="V" || token=="T" || token=="W4")
            return (depth || !result) && record_name();
        if (token=="X" && ((!depth && !result) || (reference && depth==1))) return false;
        Hint scalar;
        if (token=="X") scalar={Kind::Void,0};
        else if (token=="_N") scalar={Kind::Boolean,8};
        else if (token=="C" || token=="E") scalar={token=="C" ? Kind::Signed : Kind::Unsigned,8};
        else if (token=="F" || token=="G") scalar={token=="F" ? Kind::Signed : Kind::Unsigned,16};
        else if (token=="H" || token=="J") scalar={Kind::Signed,32};
        else if (token=="I" || token=="K") scalar={Kind::Unsigned,32};
        else if (token=="_J" || token=="_K") scalar={token=="_J" ? Kind::Signed : Kind::Unsigned,64};
        else if (token=="M" || token=="N") scalar={Kind::Float,token=="M" ? 32u : 64u};
        else if (integer_abi && (token=="D" || token=="_Q" || token=="_W" || token=="_S" || token=="_U"))
            scalar={Kind::Unsigned,token=="D" || token=="_Q" ? 8u : token=="_U" ? 32u : 16u};
        else return (depth || !result) && (token=="D" || token=="O" || token=="_W" ||
                                          token=="_Q" || token=="_S" || token=="_U");
        if (!depth && result) *result=scalar;
        return true;
    }

    Hint read(const MsFunction &fn) {
        for (unsigned i=0;i<fn.count;++i) remember(fn.names[i]);
        Hint result;
        if (!type(&result)) return {};
        result.source=Hint::Source::MsExport;
        if (tail=="XZ") return result;
        unsigned backrefs=0;
        for (unsigned n=0;n<64 && !tail.empty();++n) {
            const auto c=tail.front();
            if (c>='0' && c<='9') {
                if (unsigned(c-'0')>=backrefs) return {};
                tail.remove_prefix(1);
            } else {
                const auto size=tail.size();
                if (!type()) return {};
                if (size-tail.size()>1) ++backrefs;
            }
            if (tail=="@Z") return result;
        }
        return {};
    }
};

// The abbreviated name is for display only. No signature or overload
// is inferred from it. A mapped string view need not be NUL-terminated.
std::string cpp_function(const Image &image,View raw) {
    if (!image.symbols && raw.starts_with('?')) return microsoft_function(raw);
    if (image.is_macho() && raw.starts_with("__Z")) raw.remove_prefix(1);
    // Keep version tags, compiler clones, special names and thunks exact.
    if (raw.size()<4 || raw.size()>256 || !raw.starts_with("_Z") ||
        raw[2]=='G' || raw[2]=='T' || raw[2]=='Z' || raw.find_first_of(".@$")!=raw.npos) return {};
    char input[257],out[192]{};
    std::copy(raw.begin(),raw.end(),input);
    input[raw.size()]='\0';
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

// ELF often aliases the complete-object and base-object constructor
// or destructor. Their common spelling accompanies the shared address.
std::string lifetime_alias(const Image &image,std::uint32_t target) {
    auto [a,b]=image.symbols->load(image).alias_pair(target);
    if (auto complete=complete_lifetime_alias(a,b,image.is_macho());!complete.empty()) {
        if (complete==b) std::swap(a,b);
    } else return {};
    const auto bounds=image.function_range(target);
    if (!bounds || bounds->first!=target) return {};
    auto name=cpp_function(image,a);
    if (name.empty() || name.size()>96 || name!=cpp_function(image,b)) return {};
    return name;
}
} // namespace

std::string_view complete_lifetime_alias(View a,View b,bool macho) {
    if (a.empty() || a.size()!=b.size() || a.size()>1024) return {};
    if (b<a) std::swap(a,b);
    const auto first=a;
    const unsigned extra=macho && a.starts_with("__Z") && b.starts_with("__Z") ? 1 : 0;
    a.remove_prefix(extra);
    if (!a.starts_with("_ZN")) return {};

    char name[1025];
    std::copy(a.begin(),a.end(),name);
    name[a.size()]='\0';
    const char *positions[65];
    if (!itanium::FunctionTypes(name,positions,std::size(positions)) ||
        positions[0]<name+6 || positions[0][-1]!='E') return {};
    View path(name+3,positions[0]-1);
    View component;
    unsigned parts=0;
    while (!path.empty()) {
        const auto *end=itanium::NameComponent(path.data());
        if (!end || end<=path.data() || end>path.data()+path.size() || ++parts>24) return {};
        component=View(path.data(),end);
        path.remove_prefix(component.size());
        if (path.starts_with('I')) {
            const auto *after=itanium::TemplateArguments(path.data());
            if (!after || after>path.data()+path.size()) return {};
            path.remove_prefix(after-path.data());
        }
    }
    if (parts<2 || !(component.starts_with("C1") || component.starts_with("D1")) ||
        (component.size()!=2 && component[2]!='B')) return {};
    const auto marker=static_cast<std::size_t>(component.data()-name)+extra+1;
    if (b[marker]!='2' || b.substr(0,marker)!=first.substr(0,marker) ||
        b.substr(marker+1)!=first.substr(marker+1)) return {};
    return first;
}

InputEncoding msvc_scalar_inputs(View raw) {
    const auto fn=ms_function(raw,true,true);
    if (!fn) return {};
    if (fn->signature.ends_with("ZZ") || View("CDEFGHIJMNOPQSW").find(fn->convention)!=View::npos)
        return {{},true};
    if (fn->convention!='A' && fn->convention!='B') return {};
    if (fn->special && fn->special!='0' && fn->special!='1') return {};
    MsTypes types{fn->signature};
    for (unsigned i=0;i<fn->count;++i) types.remember(fn->names[i]);
    if (fn->special) types.tail.remove_prefix(1); // Lifetime functions encode no return type.
    else {
        Hint result;
        // A by-value aggregate return may use a separate storage pointer.
        if (!types.type(&result,true) || result.kind==Hint::Kind::Unknown) return {};
    }
    EncodedInputs layout;
    if (fn->method) layout.bits[layout.count++]=64;
    if (types.tail=="XZ") return {layout};
    std::array<Hint,10> backrefs{};
    unsigned remembered=0;
    while (layout.count<layout.bits.size() && !types.tail.empty()) {
        const char c=types.tail.front();
        Hint hint;
        if (c>='0' && c<='9') {
            const unsigned index=c-'0';
            if (index>=remembered) return {{},true};
            hint=backrefs[index];
            types.tail.remove_prefix(1);
        } else {
            const auto size=types.tail.size();
            if (!types.type(&hint,true) || !hint.bits)
                return layout.floating || layout.count>=4 ? InputEncoding{{},true} : InputEncoding{};
            if (size-types.tail.size()>1 && remembered<backrefs.size()) backrefs[remembered++]=hint;
        }
        if (hint.kind==Hint::Kind::Float) {
            if (hint.bits!=32 && hint.bits!=64) return {{},true};
            layout.floating|=1u<<layout.count;
        }
        layout.bits[layout.count++]=hint.bits;
        if (types.tail=="@Z") return {layout};
    }
    return {{},true};
}

std::string msvc_class_name(std::string_view raw) {
    if (raw.size()>256 || (!raw.starts_with(".?AV") && !raw.starts_with(".?AU"))) return {};
    MsFunction type;
    TemplatePath path{raw.substr(4),type};
    if (!path.path() || !path.rest.empty()) return {};
    std::string result;
    while (type.count) {
        if (!result.empty()) result+="::";
        result+=type.names[--type.count];
        if (type.templates&(1u<<type.count)) result+="<...>";
    }
    return result;
}

DebugTypes::ReturnHint DebugTypes::ReturnHint::msvc_export(const Image &image,std::uint32_t entry) {
    if (image.symbols || !image.pe.valid || !image.pe.pe64 || image.pe.machine!=0x8664) return {};
    const auto raw=image.export_label(entry,256);
    if (!raw.starts_with('?') || raw.find_first_of("?$",1)!=raw.npos) return {};
    const auto fn=ms_function(raw);
    if (!fn || (!fn->global && fn->count<2)) return {};
    return MsTypes{fn->signature}.read(*fn);
}

std::string compact_cpp_symbol(const Image &image,View raw,bool repeated) {
    auto fn=cpp_function(image,raw);
    // A repeat retains its exact address. Only abbreviate an ordinary
    // function identifier, never a conversion operator or a special name.
    if (repeated) {
        const auto pos=fn.rfind("::");
        if (pos!=fn.npos && fn.find("operator ")==fn.npos) {
            const auto leaf=View(fn).substr(pos+2);
            auto owner=View(fn).substr(0,pos);
            if (const auto sep=owner.rfind("::");sep!=owner.npos) owner.remove_prefix(sep+2);
            if (explicit_name(leaf) && owner.substr(0,owner.find_first_of("[<"))!=leaf)
                fn.erase(0,pos+2);
        }
    }
    return fn;
}

std::string Image::compact_callee(std::uint32_t target,bool repeated) const {
    if (project) if (auto label=project->label(target);!label.empty()) return std::string(label);
    auto name=display_name(target,256);
    if (!name.empty()) {
        if (go_code(target))
            return "+0x"+hex_rva(target)+(repeated || name.size()>96 ? "" : " -> "+name);
        if (auto fn=compact_cpp_symbol(*this,name,repeated);!fn.empty())
            return "+0x"+hex_rva(target)+" -> "+fn;
        if (name.size()<=96) return name;
    } else if (!repeated && is_elf()) {
        if (auto fn=lifetime_alias(*this,target);!fn.empty())
            return "+0x"+hex_rva(target)+" -> "+fn;
    }
    auto where="+0x"+hex_rva(target);
    name=import_thunk_name(*this,target,true,repeated);
    if (name.empty()) return where;
    return where+" -> "+name;
}
} // namespace dfa::native
