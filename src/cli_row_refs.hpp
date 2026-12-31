#pragma once
#include "cli_protocol.hpp"
#include <array>
#include <charconv>

namespace dfa::cli {
// Page-local encoding, with no retained state or effect on query costs.
// Bound the directory to the most common short session pages. Overflow
// simply leaves other spellings inline. A delta fits one decimal triad.
struct RowRefs {
    static constexpr unsigned module_limit=16, delta_limit=999;
    static constexpr unsigned min_module=8; // amortise quotes, index and separator over two uses
    struct Module {
        std::string_view name;
        bool repeated=false;
    };
    std::array<Module,module_limit> modules{};
    unsigned size=0;
    std::uint32_t previous=0;
    bool anchored=false;

    void collect(std::span<const NativeLine> lines) {
        if (lines.size()<2) return;
        for (const auto &line:lines) {
            const std::string_view s=line.text;
            const auto split=s.find('!');
            if (split==s.npos || !split) continue;
            const auto mod=s.substr(0,split);
            // No ambiguity with a literal "0!symbol", even if a binary
            // supplies that spelling after real repeated imports.
            if (mod.find_first_not_of("0123456789")==mod.npos) {size=0;return;}
            if (mod.size()<min_module || !(mod.ends_with(".dll") || mod.ends_with(".DLL")) ||
                mod.find_first_of(" \r\n\t")!=mod.npos) continue;
            unsigned i=0;
            while (i<size && modules[i].name!=mod) ++i;
            if (i<size) modules[i].repeated=true;
            else if (size<module_limit) modules[size++].name=mod;
        }
        unsigned kept=0;
        for (unsigned i=0;i<size;++i) if (modules[i].repeated) modules[kept++]=modules[i];
        size=kept;
    }

    void dictionary(std::ostream &out) const {
        if (!size) return;
        out<<"\"dll\":[";
        for (unsigned i=0;i<size;++i)
            out<<(i ? ",\"" : "\"")<<cli_json_escape(modules[i].name)<<'"';
        out<<"],";
    }

    void append(std::string &buffer,const NativeLine &line) {
        auto number=[&](std::uint32_t value,int base) {
            char digits[10];
            buffer.append(digits,std::to_chars(digits,digits+sizeof(digits),value,base).ptr);
        };
        buffer+='"';
        if (anchored && line.rva>previous && line.rva-previous<=delta_limit) {
            buffer+='+';
            number(line.rva-previous,10);
        } else number(line.rva,16);
        previous=line.rva;
        anchored=true;
        buffer+=' ';
        std::string_view text=line.text;
        for (unsigned i=0;i<size;++i) {
            const auto mod=modules[i].name;
            if (text.size()<=mod.size() || text[mod.size()]!='!' || !text.starts_with(mod)) continue;
            number(i,10);
            text.remove_prefix(mod.size());
            break;
        }
        append_json_text(buffer,text);
        buffer+='"';
    }
};
} // namespace dfa::cli
