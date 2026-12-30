#pragma once

#include "cli_protocol.hpp"
#include "header_budget.hpp"
#include "native_image.hpp"
#include <cstring>
#include <map>
#include <set>

namespace dfa::cli {
class HeaderPeLinks {
    enum Source : unsigned { Import=1, Delay=2, Forward=4 };
    static constexpr std::pair<Source,std::string_view> source_labels[]={
        {Import,"import"},{Delay,"delay_import"},{Forward,"forwarded_export"}};
    struct Forwarder {
        std::uint32_t ordinal;
        std::string_view target;
    };
    std::uint64_t delayed=0,forwarded=0;
    std::set<std::string> delay_modules;
    std::map<std::string,unsigned> contracts;
    std::vector<Forwarder> forwarders;

    static std::string lowercase(std::string_view module) {
        std::string name(module);
        for (char &c:name) if (c>='A' && c<='Z') c=static_cast<char>(c+'a'-'A');
        return name;
    }
    void api_set(std::string_view name,Source source) {
        if (name.ends_with(".dll")) name.remove_suffix(4);
        if (!(name.starts_with("api-") || name.starts_with("ext-"))) return;
        // Recognize a named versioned contract. Leave loader/host resolution
        // out of the file summary.
        const auto version=name.rfind("-l");
        if (version<=4 || version==name.npos) return;
        const auto family=name.substr(4,version-4);
        if (family.find_first_not_of("abcdefghijklmnopqrstuvwxyz0123456789-")!=name.npos) return;
        auto tail=name.substr(version+2);
        for (unsigned part=0;part<3;++part) {
            const auto dash=tail.find('-');
            const auto token=tail.substr(0,dash);
            if (token.empty() || token.find_first_not_of("0123456789")!=token.npos ||
                ((dash==tail.npos)!=(part==2))) return;
            if (part<2) tail.remove_prefix(dash+1);
        }
        contracts[std::string(name)]|=source;
    }
    static std::uint32_t read(const std::uint8_t *p) {
        std::uint32_t value;
        std::memcpy(&value,p,sizeof(value));
        return value;
    }
public:
    std::uint64_t imports=0;
    bool complete=true;
    explicit HeaderPeLinks(const native::Image &image,bool full) {
        const auto ranges=image.pe_import_ranges(&complete);
        for (const auto &range:ranges) {
            imports+=range.count;
            const auto dll=lowercase(image.pe_import_module(range));
            if (range.delayed) delayed+=range.count;
            if (dll.empty()) {complete=false;continue;}
            if (range.delayed) delay_modules.insert(dll);
            api_set(dll,range.delayed ? Delay : Import);
        }
        const auto table=image.pe_export_addresses();
        if (!table) {complete=false;return;}
        if (table->targets.empty()) return;
        const auto count=table->targets.size()/4;
        const auto base=read(table->header.data()+16);
        const auto limit=std::min(count,HeaderBudget::export_slots);
        if (limit<count) complete=false;
        const auto dir=image.xref_dirs.exports;
        for (std::size_t i=0;i<limit;++i) {
            const auto rva=read(table->targets.data()+4*i);
            if (rva<dir.rva || rva-dir.rva>=dir.size) continue;
            const auto target=image.pe_export_forwarder(rva);
            if (target.empty() || i>UINT32_MAX-base) {complete=false;continue;}
            ++forwarded;
            if (full && forwarders.size()<HeaderBudget::visible_links)
                forwarders.push_back({base+static_cast<std::uint32_t>(i),target});
            api_set(lowercase(target.substr(0,target.rfind('.'))),Forward);
        }
    }

    void print(std::ostream &out,bool json,bool full) const {
        if (!delayed && !forwarded && contracts.empty() && complete && !full) return;
        if (!json) {
            out<<"  delay_imports="<<delayed<<"  forwarded_exports="<<forwarded
               <<"  api_set_contracts="<<contracts.size();
            if (!complete) out<<"  incomplete PE link tables";
            return;
        }
        out<<",\"pe_links\":{\"complete\":"<<(complete ? "true" : "false");
        if (full || !complete || delayed || forwarded)
            out<<",\"delay_imports\":"<<delayed<<",\"delay_module_count\":"<<delay_modules.size()
               <<",\"forwarded_exports\":"<<forwarded;
        out<<",\"api_set_contract_count\":"<<contracts.size();
        if (full) print_details(out,json);
        out<<'}';
    }
    void print_details(std::ostream &out,bool json) const {
        std::size_t n=0;
        if (json) out<<",\"delay_modules\":[";
        for (const auto &dll:delay_modules) {
            if (n++==HeaderBudget::visible_links) break;
            if (json) out<<(n==1 ? "\"" : ",\"")<<cli_json_escape(dll)<<'"';
            else out<<"\n  delay import "<<dll;
        }
        if (json) out<<"],\"forwarders\":[";
        for (const auto &row:forwarders) {
            if (json) out<<(&row==forwarders.data() ? "" : ",")<<"{\"ordinal\":"<<row.ordinal
                         <<",\"target\":\""<<cli_json_escape(row.target)<<"\"}";
            else out<<"\n  forward #"<<row.ordinal<<" -> "<<row.target;
        }
        if (json) out<<"],\"api_set_contracts\":[";
        n=0;
        for (const auto &[name,sources]:contracts) {
            if (n++==HeaderBudget::visible_links) break;
            if (json) out<<(n==1 ? "" : ",")<<"{\"name\":\""<<cli_json_escape(name)<<"\",\"sources\":[";
            else out<<"\n  API-set "<<name;
            bool shown=false;
            for (const auto &[source,label]:source_labels) {
                if (!(sources&source)) continue;
                if (json) out<<(shown ? ",\"" : "\"")<<label<<'"';
                else out<<' '<<label;
                shown=true;
            }
            if (json) out<<"]}";
        }
        if (json) out<<']';
    }
};
} // namespace dfa::cli
