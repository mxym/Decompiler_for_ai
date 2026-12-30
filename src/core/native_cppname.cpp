#include "native_function.hpp"
#include "native_cppname.hpp"
#include "native_call_inputs.hpp"
#include "native_decode.hpp"
#include "demangle.hpp"
#include "display/rust_symbol.hpp"
#include <algorithm>
#include <array>
#include <charconv>
#include <cstring>
#include <optional>
#include <unordered_set>

namespace dfa::native {
namespace {
using View=std::string_view;
using Hint=DebugTypes::ReturnHint;
// Bound abbreviated Itanium display to the existing input and output sizes.
constexpr std::size_t itanium_name_bytes=1024;
constexpr std::size_t itanium_display_bytes=192;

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
    // Only for an address-unique PDB public. Its type arguments are
    // skipped, never used to infer a parameter, class or return width.
    bool public_display=false;

    bool nested_type(unsigned depth) {
        if (depth>10 || rest.empty()) return false;
        if (rest.starts_with("$$V")) { rest.remove_prefix(3);return true; }
        if (rest.starts_with("$$A6A")) {
            rest.remove_prefix(5);
            if (!argument(depth+1)) return false;
            if (rest.starts_with("XZ")) { rest.remove_prefix(2);return true; }
            while (!rest.starts_with("@Z")) if (!argument(depth+1)) return false;
            rest.remove_prefix(2);
            return true;
        }
        // References, pointers and cv-qualified template arguments.
        if (rest.starts_with("$$C")) rest.remove_prefix(3);
        else {
            if (rest.starts_with("$$Q")) rest.remove_prefix(3);
            else if (View("APQRS").find(rest[0])!=View::npos) rest.remove_prefix(1);
            else return false;
            if (rest.starts_with('E')) rest.remove_prefix(1);
        }
        if (rest.empty() || View("ABCD").find(rest[0])==View::npos) return false;
        rest.remove_prefix(1);
        return argument(depth+1);
    }

    bool argument(unsigned depth) {
        if (!budget || rest.empty()) return false;
        --budget;
        const auto code=rest.front();
        if (public_display && (View("APQRS").find(code)!=View::npos || rest.starts_with("$$")))
            return nested_type(depth);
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
        if (public_display && code=='$' && rest.starts_with('0')) {
            rest.remove_prefix(1);
            const auto end=rest.find('@');
            if (!end || end>16 || rest.substr(0,end).find_first_not_of("ABCDEFGHIJKLMNOP")!=View::npos)
                return false;
            rest.remove_prefix(end+1);
            return true;
        }
        if (code=='W' && rest.starts_with('4')) rest.remove_prefix(1);
        else if (code!='U' && code!='V' && code!='T') return false;
        return path(depth+1);
    }

    bool path(unsigned depth=0) {
        if (depth>(public_display ? 10u : 4u) || rest.empty() || rest.front()=='@') return false;
        while (!rest.empty() && rest.front()!='@') {
            if (!budget) return false;
            --budget;
            // A back-reference inside an elided type never supplies a
            // displayed component. Keep the outer path fully explicit.
            if (public_display && depth && rest.front()>='0' && rest.front()<='9') {
                rest.remove_prefix(1);
                continue;
            }
            const bool templated=rest.starts_with("?$");
            if (templated) rest.remove_prefix(2);
            const auto end=rest.find('@');
            if (end==View::npos) return false;
            const auto atom=rest.substr(0,end);
            if (!explicit_name(atom) && !(public_display && depth && !templated &&
                atom.size()==41 && atom.starts_with("<lambda_") && atom.back()=='>' &&
                atom.substr(8,32).find_first_not_of("0123456789abcdefABCDEF")==View::npos)) return false;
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
std::optional<MsFunction> ms_function(View raw,bool display=false,bool inputs=false,bool public_display=false) {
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
        TemplatePath path{raw,fn,public_display ? 192u : 64u,public_display};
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

std::string microsoft_function(View raw,bool public_display=false) {
    if (public_display && (raw.starts_with("??2@YA") || raw.starts_with("??3@YA")) &&
        raw.ends_with("@Z") && raw.find_first_not_of("?@_ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789")==View::npos)
        return raw[2]=='2' ? "operator new" : "operator delete";
    const auto fn=ms_function(raw,true,false,public_display);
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
std::string itanium_name(View raw,bool objects=false) {
    // Clones, version tags, and unsupported special names keep their raw spelling.
    if (raw.size()<4 || raw.size()>itanium_name_bytes || !raw.starts_with("_Z") ||
        raw[2]=='G' || raw.find_first_of(".@$")!=raw.npos || raw.find('\0')!=raw.npos) return {};
    View kind;
    if (raw[2]=='T' || raw[2]=='Z') {
        if (!objects) return {};
        if (raw.starts_with("_ZTS")) kind="typeinfo name for ";
        else if (raw.starts_with("_ZTI")) kind="typeinfo for ";
        else if (raw.starts_with("_ZTV")) kind="vtable for ";
        else if (raw.starts_with("_ZZ")) kind="local data ";
        else return {};
    }
    char input[itanium_name_bytes+1],out[itanium_display_bytes]{};
    std::copy(raw.begin(),raw.end(),input);
    input[raw.size()]='\0';
    if (kind.empty() ? !itanium::Demangle(input,out,sizeof(out)) :
                       !itanium::DemangleObject(input,out,sizeof(out))) return {};
    View name(out);
    if (name.find('?')!=name.npos) return {};
    if (kind.empty()) {
        if (!name.ends_with("()")) return {};
        name.remove_suffix(2);
    }
    // Mark elided template arguments explicitly. Keep the ABI namespace.
    std::string result(kind);
    for (;;) {
        const auto i=name.find("<>");
        if (i==name.npos) break;
        result.append(name.substr(0,i)).append("<...>");
        name.remove_prefix(i+2);
    }
    result.append(name);
    return result;
}

std::string cpp_function(const Image &image,View raw) {
    if (image.is_macho() && raw.starts_with("__Z")) raw.remove_prefix(1);
    if (image.legacy_text) {
        if (!image.symbols && raw.starts_with('?')) return microsoft_function(raw);
        return itanium_name(raw);
    }
    return short_symbol(raw);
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

std::string short_symbol(View raw) {
    if (raw.starts_with('?')) return microsoft_function(raw,true);
    if (raw.starts_with("_R") || raw.starts_with("_ZN"))
        if (auto rust=display::rust_symbol(raw);!rust.empty()) return rust;
    return itanium_name(raw,true);
}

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

namespace {
std::string abbreviation(std::string fn,bool repeated) {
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

} // namespace

std::string compact_cpp_symbol(const Image &image,View raw,bool repeated) {
    auto fn=cpp_function(image,raw);
    if (fn.empty() && raw.size()>64 && raw.starts_with("_Z")) {
        // Keep clone identity. Neither the unadorned name nor the clone
        // inherits a signature here. Versions and other suffixes stay raw.
        const auto pos=raw.find('.');
        auto tag=pos==raw.npos ? View{} : raw.substr(pos);
        if (tag.starts_with(".isra.")) tag.remove_prefix(6);
        else if (tag.starts_with(".constprop.")) tag.remove_prefix(11);
        else tag={};
        if (!tag.empty() && tag.size()<=10 && tag.find_first_not_of("0123456789")==View::npos) {
            fn=cpp_function(image,raw.substr(0,pos));
            if (!fn.empty()) fn+=raw.substr(pos);
        }
    }
    return abbreviation(std::move(fn),repeated);
}

// A PE incremental-link table is outside function ranges and consists of
// adjacent rel32 thunks. Isolated tail calls, hot-patch slots, and jumps
// into the middle of a body do not establish a second entry point.
std::optional<std::uint32_t> Image::incremental_target(std::uint32_t entry) const {
    if (symbols || dump || pe.machine!=0x8664 || !pe.pe64 || !entry || entry>=pe.image_size) return {};
    const auto code=at(entry,true);
    if (code.size()<5 || code.front()!=0xe9 || runtime_piece(entry)) return {};
    for (unsigned before: {5u,0u,10u}) {
        if (entry<before) continue;
        const auto start=entry-before;
        const auto data=at(start,true);
        if (data.size()<15 || pe.image_size-start<15 || data[0]!=0xe9 || data[5]!=0xe9 || data[10]!=0xe9 ||
            !contiguous_code(start,15) || !readonly_section(start,15,true) ||
            !loader_unchanged(start,15)) continue;
        bool valid=true;
        std::uint32_t result=0;
        for (unsigned i=0;i<15;++i) {
            if (runtime_piece(start+i)) {valid=false;break;}
            if (i%5) continue;
            std::int32_t delta;
            std::memcpy(&delta,data.data()+i+1,4);
            const auto dest=std::int64_t(start)+i+5+delta;
            if (dest<=0 || dest>=pe.image_size || (dest>=start && dest<start+15)) {valid=false;break;}
            const auto target=static_cast<std::uint32_t>(dest);
            if (at(target,true).empty()) {valid=false;break;}
            if (i==before) result=target;
        }
        if (!valid || !result) continue;
        if (const auto fn=runtime_piece(result);fn && (fn->entry!=result || fn->begin!=result)) return {};
        return result;
    }
    return {};
}

std::string Image::public_callee(std::uint32_t target,bool repeated) const {
    if (project || symbols || !input_path || go_code(target)) return {};
    const auto *local=local_pdb();
    if (!local || !local->available()) return {};
    auto raw=local->public_label(*this,target);
    if (raw.empty())
        if (const auto implementation=incremental_target(target))
            raw=local->public_label(*this,*implementation);
    if (raw.starts_with('?')) {
        auto fn=microsoft_function(raw,true);
        if (fn.size()<=96) return abbreviation(std::move(fn),repeated);
    }
    return {};
}

// A header is a navigation shortcut to a witnessed operation, not a claim
// that a whole routine is equivalent to that operation. Keep overloads and
// compiler clones separate even when their abbreviated names are equal.
NativeAnswer library_outline(const Image &image,const FunctionCode &code,FunctionBody &body,bool map) {
    NativeAnswer result;
    if (image.project || code.fragment || code.inferred || code.windowed || code.overlap ||
        !code.bound || !code.partial.empty() || code.resume_rva) return result;
    const auto size=body.compact_rows.empty() ? body.rows.size() : body.compact_rows.size();
    if (size<=2*default_native_limit || code.ops.size()>4096) return result;

    std::array<std::uint32_t,default_native_limit> visible;
    for (unsigned i=0;i<visible.size();++i)
        visible[i]=(body.compact_rows.empty() ? body.rows[i] : body.compact_at(body.compact_rows[i])).rva;
    struct Operation {
        std::string name;
        std::uint32_t target;
        std::vector<std::uint32_t> sites;
    };
    std::vector<Operation> actions;
    std::unordered_set<std::uint32_t> checked;
    for (const auto &[ip,op]:code.ops) {
        if (op.ins.meta.category!=ZYDIS_CATEGORY_CALL || op.no_return || !op.direct ||
            !op.ins.raw.imm[0].is_relative) continue;
        const auto target=*op.direct;
        if (auto it=std::ranges::find(actions,target,&Operation::target);it!=actions.end()) {
            it->sites.push_back(ip);
            continue;
        }
        if (actions.size()==2 || !checked.emplace(target).second) continue;
        if (std::ranges::find(visible,ip)!=visible.end()) continue;

        // Classify the referenced declaration, never a substring or the
        // caller's name. A raw mangled name cannot contain C++ scope tokens.
        auto raw=image.display_name(target,1024);
        auto name=compact_cpp_symbol(image,raw,false);
        if (raw.empty()) {
            name=import_thunk_name(image,target,true);
            if (name.empty()) name=image.public_callee(target);
            else if (name.starts_with("got:")) name.erase(0,4);
            else if (const auto pos=name.rfind('!');pos!=name.npos) name.erase(0,pos+1);
        }
        if (!name.starts_with("std::") || name.size()>80) continue;
        actions.push_back({std::move(name),target,{ip}});
    }
    for (auto &op:actions) {
        auto text="call "+op.name+" +0x"+hex_rva(op.target);
        if (op.sites.size()>1) text+=" x"+std::to_string(op.sites.size());
        auto &line=result.lines.emplace_back(NativeLine{op.sites.front(),std::move(text)});
        if (map) {
            line.has_sources=true;
            auto &group=result.sources.emplace_back();
            group.rvas=std::move(op.sites);
            group.ends.push_back(static_cast<std::uint32_t>(group.rvas.size()));
        }
    }
    return result;
}

std::string Image::compact_callee(std::uint32_t target,bool repeated) const {
    if (project) if (auto label=project->label(target);!label.empty()) return std::string(label);
    auto name=display_name(target,1024);
    if (name.empty()) name=debug::label(*this,target,true,256);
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
    const bool unlabeled=name.empty();
    name=import_thunk_name(*this,target,true,repeated);
    if (name.empty() && unlabeled) name=public_callee(target,repeated);
    if (name.empty()) return where;
    return where+" -> "+name;
}
} // namespace dfa::native
