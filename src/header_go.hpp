#pragma once

#include "cli_protocol.hpp"
#include "debug/go_metadata.hpp"
#include "native_image.hpp"

namespace dfa::cli {
class HeaderGo {
    std::optional<native::GoBuildInfo> build;
    std::optional<native::GoTypePreview> metadata;

    void print_types(std::ostream &out,bool json) const {
        const auto &m=*metadata;
        if (json) {
            out<<",\"type_links\":{\"count\":"<<m.link_count<<",\"struct_count\":"<<m.structs;
            if (!m.status.empty()) out<<",\"status\":\""<<m.status<<'"';
            out<<",\"structs\":[";
        } else {
            out<<"\n  Go type links="<<m.link_count<<" structs="<<m.structs;
            if (!m.status.empty()) out<<"  "<<m.status;
        }
        for (const auto &type:m.types) {
            if (json) out<<(&type==m.types.data() ? "" : ",")<<"{\"name\":\""<<cli_json_escape(type.name)
                         <<"\",\"at\":\""<<hex_address(type.rva)<<"\",\"size\":"<<type.size
                         <<",\"field_count\":"<<type.field_count<<",\"fields\":[";
            else out<<"\n    "<<type.name<<" "<<hex_address(type.rva)<<" size="<<type.size;
            for (const auto &field:type.fields) {
                if (json) {
                    out<<(&field==type.fields.data() ? "" : ",")<<"{\"name\":\""<<cli_json_escape(field.name)
                       <<"\",\"type\":\""<<cli_json_escape(field.type)<<"\",\"offset\":"<<field.offset
                       <<",\"at\":\""<<hex_address(field.rva)<<"\",\"embedded\":"<<(field.embedded ? "true" : "false")<<'}';
                } else {
                    out<<"\n      +"<<hex_address(field.offset)<<"  "<<field.name<<' '<<field.type;
                    if (field.embedded) out<<"  embedded";
                    out<<"  "<<hex_address(field.rva);
                }
            }
            if (json) out<<"]}";
            else if (type.fields.size()<type.field_count) out<<"\n      +"<<type.field_count-type.fields.size()<<" fields";
        }
        if (json) out<<"]}";
        else if (m.types.size()<m.structs) out<<"\n    +"<<m.structs-m.types.size()<<" structs";
    }
public:
    HeaderGo(const native::Image &image,bool full):build(native::read_go_buildinfo(image,full)) {
        if (build && full) metadata=native::read_go_types(image,*build);
    }
    std::string_view build_gap() const {
        return build && build->module_incomplete ? "incomplete Go build information" : "";
    }
    std::string_view types_gap() const { return metadata ? metadata->status : ""; }
    void print(std::ostream &out,bool json) const {
        if (!build) return;
        const auto &b=*build;
        if (json) {
            out<<",\"go\":{\"version\":\""<<cli_json_escape(b.version)<<"\",\"at\":\""<<hex_address(b.rva)<<'"';
            if (!b.path.empty()) out<<",\"path\":\""<<cli_json_escape(b.path)<<'"';
            if (!b.module.empty()) out<<",\"module\":\""<<cli_json_escape(b.module)<<'"';
            if (!b.module_version.empty()) out<<",\"module_version\":\""<<cli_json_escape(b.module_version)<<'"';
            if (b.module_incomplete) out<<",\"module_incomplete\":true";
            if (metadata) {
                const auto rows=[&](std::string_view key,unsigned count,const auto &lines) {
                    if (!count) return;
                    out<<",\""<<key<<"_count\":"<<count<<",\""<<key<<"\":[";
                    for (const auto &line:lines)
                        out<<(&line==lines.data() ? "\"" : ",\"")<<cli_json_escape(line)<<'"';
                    out<<']';
                };
                rows("dependencies",b.dependency_count,b.dependencies);
                rows("settings",b.setting_count,b.settings);
                print_types(out,json);
            }
            out<<'}';
        } else {
            out<<"\n  Go "<<b.version<<"  "<<hex_address(b.rva);
            if (!b.path.empty()) out<<"  "<<b.path;
            if (!b.module.empty() && b.module!=b.path) out<<"  module "<<b.module;
            if (!b.module_version.empty()) out<<"  "<<b.module_version;
            if (b.module_incomplete) out<<"  "<<build_gap();
            if (metadata) print_types(out,json);
        }
    }
};
} // namespace dfa::cli
