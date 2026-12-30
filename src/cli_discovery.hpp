#pragma once
#include "cli_registry.hpp"
#include <charconv>

namespace dfa::cli {
struct ListOptions {
    NativeSort sort=NativeSort::Address;
    std::uint32_t min_length=4,max_length=UINT32_MAX,min_refs=0;
    void apply(NativeRequest &q) const {
        q.sort=sort;
        q.min_length=min_length;
        q.max_length=max_length;
        q.min_refs=min_refs;
    }
    bool order(std::string_view name) {
        if (sort!=NativeSort::Address) return false;
        if (name=="size") sort=NativeSort::Size;
        else if (name=="refs") sort=NativeSort::Refs;
        else if (name=="calls") sort=NativeSort::Calls;
        else if (name=="switches") sort=NativeSort::Switches;
        else if (name=="strings") sort=NativeSort::Strings;
        else return false;
        return true;
    }
    std::string parse(NativeMode &mode,std::string_view &selector) {
        using M=NativeMode;
        if (mode==M::List) {
            const auto first=selector.find(',');
            auto opts=selector.substr(first==selector.npos ? selector.size() : first);
            const auto spec=selector.substr(0,first);
            const auto colon=spec.find(':');
            const auto kind=spec.substr(0,colon);
            selector=colon==spec.npos ? std::string_view{} : spec.substr(colon+1);
            if (kind=="functions") mode=M::Functions;
            else if (kind=="symbols") mode=M::Symbols;
            else if (kind=="exports") mode=M::Exports;
            else if (kind=="switches") mode=M::Switches;
            else if (kind=="imports") mode=M::Imports;
            else if (kind=="sections") mode=M::Sections;
            else if (kind=="strings") mode=M::Strings;
            else if (kind=="summary") mode=M::FunctionSummary;
            else return "unknown list kind (see --help=commands)";
            if (mode==M::FunctionSummary && selector.empty()) return "expected summary:ADDR";
            unsigned used=0;
            while (!opts.empty()) {
                opts.remove_prefix(1);
                const auto item=opts.substr(0,opts.find(','));
                opts.remove_prefix(item.size());
                const auto eq=item.find('=');
                if (eq==item.npos || eq+1==item.size()) return "expected a list option KEY=VALUE";
                const auto name=item.substr(0,eq),value=item.substr(eq+1);
                if (name=="sort") {
                    if (!order(value)) return "unknown or duplicate list sort";
                    continue;
                }
                if (mode!=M::Strings) return "length and reference filters require list strings";
                const unsigned bit=name=="min-length" ? 1 : name=="max-length" ? 2 : name=="min-refs" ? 4 : 0;
                if (!bit || (used&bit)) return "unknown or duplicate list filter";
                used|=bit;
                auto &n=bit==1 ? min_length : bit==2 ? max_length : min_refs;
                const auto end=value.data()+value.size();
                const auto parsed=std::from_chars(value.data(),end,n);
                if (parsed.ec!=std::errc{} || parsed.ptr!=end || (!n && bit!=4))
                    return "invalid decimal list filter";
            }
            if (max_length<min_length) return "max-length is smaller than min-length";
        }
        if (sort!=NativeSort::Address && mode!=M::Functions &&
            !(mode==M::Sections && sort==NativeSort::Size) &&
            !(mode==M::Strings && (sort==NativeSort::Refs || sort==NativeSort::Size)))
            return "--sort requires functions, strings (size or refs), or sections (size)";
        return {};
    }
};
} // namespace dfa::cli
