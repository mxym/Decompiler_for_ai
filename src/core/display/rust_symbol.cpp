#include "rust_symbol.hpp"
#include "dfa/utf8.hpp"

#include <array>
#include <charconv>
#include <cstdint>

namespace dfa::native::display {
namespace {
using View=std::string_view;
// V0 can expand back-references, so preserve its existing input/output limit.
constexpr std::size_t max_v0_symbol_bytes=1024;
// Legacy decoding never expands the byte count. Match the PE export spelling
// reader's 4096-byte range, including its NUL terminator.
constexpr std::size_t max_legacy_symbol_bytes=4095;
constexpr unsigned max_path_depth=32;
constexpr unsigned max_parse_nodes=256;
constexpr View ascii_identifier="_abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789";
constexpr View hex_digits="0123456789abcdef";

bool digit(char c) { return c>='0' && c<='9'; }
bool letters(View part) {
    return !part.empty() && part.find_first_not_of(ascii_identifier)==part.npos;
}

bool legacy_escape(View code,std::string &name) {
    constexpr std::array<View,8> tags{"SP","BP","RF","LT","GT","LP","RP","C"};
    constexpr View chars="@*&<>(),";
    for (std::size_t i=0;i<tags.size();++i) if (code==tags[i]) {
        name+=chars[i];
        return true;
    }
    if (!code.starts_with('u')) return false;
    code.remove_prefix(1);
    if (code.size()<2 || code.size()>6 || (code.size()>2 && code.front()=='0') ||
        code.find_first_not_of(hex_digits)!=View::npos) return false;
    std::uint32_t scalar=0;
    const auto parsed=std::from_chars(code.data(),code.data()+code.size(),scalar,16);
    if (parsed.ec!=std::errc{} || scalar<0x20 || (scalar>=0x7f && scalar<=0x9f) ||
        (scalar>=0xd800 && scalar<=0xdfff) || scalar>0x10ffff) return false;
    // Encode the validated Unicode scalar without changing the original raw name.
    append_utf8_cp(name,scalar);
    return true;
}

std::string rust_legacy(View raw) {
    if (!raw.ends_with('E')) return {};
    raw.remove_suffix(1);
    std::string name;
    while (!raw.empty()) {
        std::size_t length=0;
        const auto end=raw.data()+raw.size();
        const auto n=std::from_chars(raw.data(),end,length);
        if (n.ec!=std::errc{} || !length || length>std::size_t(end-n.ptr) || raw.front()=='0') return {};
        raw.remove_prefix(n.ptr-raw.data());
        auto part=raw.substr(0,length);
        raw.remove_prefix(length);
        // The hash distinguishes the Rust encoding from ordinary Itanium _ZN names.
        if (raw.empty()) {
            if (part.size()!=17 || !part.starts_with('h') || part.substr(1).find_first_not_of(hex_digits)!=part.npos)
                return {};
            return name;
        }
        if (!name.empty()) name+="::";
        if (part.starts_with("_$")) part.remove_prefix(1);
        while (!part.empty()) {
            if (part.starts_with("..")) { name+="::"; part.remove_prefix(2); }
            else if (part.starts_with('$')) {
                const auto close=part.find('$',1);
                if (close==part.npos) return {};
                if (!legacy_escape(part.substr(1,close-1),name)) return {};
                part.remove_prefix(close+1);
            } else {
                const char ch=part.front();
                if (ch!='.' && ascii_identifier.find(ch)==ascii_identifier.npos) return {};
                name+=ch;
                part.remove_prefix(1);
            }
        }
    }
    return {};
}

// V0 back-references are offsets from the start after _R. Recursion and
// total work are bounded because several references can share a long prefix.
class V0 {
    View input;
    std::size_t pos=0;
    unsigned nodes=max_parse_nodes;

    char peek() const { return pos<input.size() ? input[pos] : '\0'; }
    char take() { return pos<input.size() ? input[pos++] : '\0'; }
    bool eat(char c) { if (peek()!=c) return false; ++pos; return true; }
    bool enter(unsigned depth) { return depth<max_path_depth && nodes && --nodes; }
    bool base62(std::size_t &value) {
        value=0;
        if (eat('_')) return true;
        constexpr View digits="0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";
        while (const char c=take()) {
            if (c=='_') { ++value; return true; }
            const auto d=digits.find(c);
            if (d==digits.npos || value>(SIZE_MAX-62)/62) return false;
            value=value*62+d;
        }
        return false;
    }
    bool disambiguator() {
        std::size_t ignored;
        return !eat('s') || base62(ignored);
    }
    bool identifier(View &text) {
        const bool punycode=eat('u');
        const auto start=pos;
        if (!digit(peek())) return false;
        std::size_t count=0;
        // Nested anonymous namespaces have adjacent empty identifiers.
        // Each zero consumes only its own production.
        if (!eat('0')) {
            while (digit(peek())) {
                count=count*10+unsigned(take()-'0');
                if (count>input.size()) return false;
            }
        }
        if (pos==start) return false;
        eat('_');
        if (count>input.size()-pos) return false;
        text=input.substr(pos,count);
        pos+=count;
        // Leave Unicode identifiers decorated until their spelling can be reproduced exactly.
        return !punycode && (text.empty() || letters(text));
    }
    static bool append(std::string &result,View part) {
        if (part.size()+result.size()>max_v0_symbol_bytes) return false;
        result+=part;
        return true;
    }
    bool lifetime() {
        std::size_t ignored;
        return base62(ignored);
    }
    bool constant(unsigned depth) {
        if (!enter(depth)) return false;
        if (eat('p')) return true;
        constexpr View scalar="abchijlmnstuxy";
        if (!peek() || scalar.find(take())==scalar.npos) return false;
        eat('n');
        const auto start=pos;
        while (peek() && hex_digits.find(peek())!=hex_digits.npos) ++pos;
        return pos>start && eat('_');
    }
    template<class Parse> bool backref(std::size_t tag,Parse parse) {
        std::size_t target;
        if (!base62(target) || target>=tag) return false;
        const auto next=pos;
        pos=target;
        const bool valid=parse() && pos<=tag;
        pos=next;
        return valid;
    }
    bool type(unsigned depth) {
        if (!enter(depth)) return false;
        const auto start=pos;
        const char tag=take();
        if (tag && View("abcdefghijklmnopstuvxyz").find(tag)!=View::npos) return true;
        switch (tag) {
        case 'B': return backref(start,[&] {return type(depth+1);});
        case 'R': case 'Q': return (!eat('L') || lifetime()) && type(depth+1);
        case 'P': case 'O': case 'S': return type(depth+1);
        case 'A': return type(depth+1) && constant(depth+1);
        case 'T':
            while (!eat('E')) if (!type(depth+1)) return false;
            return true;
        default:
            pos=start;
            std::string ignored;
            return path(ignored,depth+1);
        }
    }
    bool path(std::string &out,unsigned depth) {
        if (!enter(depth)) return false;
        const auto start=pos;
        switch (take()) {
        case 'C': {
            View part;
            return disambiguator() && identifier(part) && !part.empty() && append(out,part);
        }
        case 'N': {
            const char ns=take();
            View part;
            if (!((ns>='a' && ns<='z') || (ns>='A' && ns<='Z')) || !path(out,depth+1) || !disambiguator() ||
                !identifier(part)) return false;
            if (ns=='C') return append(out,"::{closure}");
            if (ns=='S') return append(out,"::{shim}");
            return !part.empty() && append(out,"::") && append(out,part);
        }
        case 'I': {
            if (!path(out,depth+1) || peek()=='E') return false;
            while (!eat('E')) {
                if (eat('L')) { if (!lifetime()) return false; }
                else if (eat('K')) { if (!constant(depth+1)) return false; }
                else if (!type(depth+1)) return false;
            }
            return append(out,"<...>");
        }
        case 'M': case 'X': case 'Y': {
            const char tag=input[start];
            std::string owner;
            if (tag!='Y' && (!disambiguator() || !path(owner,depth+1))) return false;
            if (!type(depth+1)) return false;
            if (tag!='M') {
                std::string trait;
                if (!path(trait,depth+1)) return false;
                return append(out,"<... as ") && append(out,trait) && append(out,">");
            }
            return append(out,owner) && append(out,"::<impl>");
        }
        case 'B': return backref(start,[&] {return path(out,depth+1);});
        default: return false;
        }
    }

public:
    explicit V0(View raw):input(raw) {}
    std::string name() {
        std::string out;
        if (!path(out,0)) return {};
        if (pos<input.size()) {
            std::string instantiating_crate;
            if (!path(instantiating_crate,0) || pos!=input.size()) return {};
        }
        return out;
    }
};
}

std::string rust_symbol(View raw) {
    if (raw.starts_with("_R") && raw.size()<=max_v0_symbol_bytes) return V0(raw.substr(2)).name();
    if (raw.starts_with("_ZN") && raw.size()<=max_legacy_symbol_bytes) return rust_legacy(raw.substr(3));
    return {};
}
}
