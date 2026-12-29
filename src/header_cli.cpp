#include "header_cli.hpp"
#include "embedded_paths.hpp"
#include "cli_protocol.hpp"
#include "dfa/pe.hpp"
#include "dfa/minidump.hpp"
#include "dfa/utf8.hpp"
#include "dfa/preflight.hpp"
#include <sstream>
#include <unordered_set>
namespace dfa::cli {
static std::string_view header_label_zh(std::string_view label) {
    static constexpr std::pair<std::string_view,std::string_view> labels[] = {
        {"unknown", "未知格式"}, {"script", "脚本"}, {"JavaScript-like script", "类 JavaScript 脚本"},
        {"PE executable", "PE 可执行文件"}, {"MZ/DOS-like", "类 MZ/DOS 格式"},
        {"ELF-like", "类 ELF 格式"}, {"JVM Class", "JVM 类文件"}, {"Mach-O/JVM candidate", "Mach-O/JVM"},
        {"CPython bytecode", "CPython 字节码"}, {"V8 JavaScript code cache", "V8 JavaScript 代码缓存"},
        {"V8 code-cache candidate", "V8 代码缓存"}, {"Unreal IoStore TOC", "Unreal IoStore 目录表"},
        {"entry_rva", "入口相对虚拟地址"}, {"entry_va", "入口虚拟地址"}, {"entry_file_offset", "入口文件偏移"}
    };
    for (const auto &[en,zh] : labels)
        if (label == en) return zh;
    return label;
}

static std::string pe_machine_name(std::uint16_t machine) {
    switch (machine) {
        case 0x014c: return "x86";
        case 0x8664: return "x64";
        case 0xaa64: return "ARM64";
        case 0x01c4: return "ARMv7";
        default: {
            std::ostringstream out;
            out << "0x" << std::hex << machine;
            return out.str();
        }
    }
}
static std::string elf_machine_name(std::uint16_t m){switch(m){case 3:return"x86";case 40:return"ARM";case 62:return"x86-64";case 183:return"AArch64";case 243:return"RISC-V";case 8:return"MIPS";default:return"EM_"+std::to_string(m);}}
static std::string macho_cpu_name(std::int32_t c){auto u=static_cast<std::uint32_t>(c);switch(u){case 7:return"x86";case 0x01000007:return"x86_64";case 12:return"ARM";case 0x0100000c:return"arm64";case 0x0200000c:return"arm64_32";case 18:return"PowerPC";case 0x01000012:return"PowerPC64";default:{std::ostringstream o;o<<"CPU_0x"<<std::hex<<u;return o.str();}}}

struct PdbMetadata {
    std::vector<std::string_view> paths;
    bool incomplete=false;
    bool distinct=false;

    PdbMetadata(std::span<const std::uint8_t> data,const PeInfo &pe) {
        const auto records=read_pe_codeviews(data,pe);
        incomplete=records.incomplete;
        std::unordered_set<std::string_view> seen;
        for (const auto &cv:records.entries) {
            const auto &first=records.entries.front();
            distinct|=first.age!=cv.age || !std::ranges::equal(first.guid,cv.guid) || first.path!=cv.path;
            const auto path=cv.path;
            if (path.empty() || path.size()>2048 || !valid_utf8(path) ||
                std::ranges::any_of(path,[](unsigned char c){return c<32 || c==127;})) {
                incomplete=true;
                continue;
            }
            // The embedded path is a literal, not a local filesystem key.
            // Preserve the first occurrence and exact spelling.
            if (seen.insert(path).second) paths.push_back(path);
        }
    }
};

static std::string address_value(std::uint64_t value,bool v2) {
    return v2 ? "\""+hex_address(value)+"\"" : std::to_string(value);
}
static void finish_header(std::ostream &out,bool more,std::uint64_t next,
                          std::initializer_list<std::string_view> gaps={}) {
    out<<','<<v2_version;
    v2_coverage(out,"header",{},gaps);
    out<<",\"next\":";
    if (more) out<<"{\"skip\":"<<next<<'}';
    else out<<"null";
}
static void pe_metadata(const PeInfo &pe,std::size_t bytes,const PdbMetadata &pdb,bool json,bool chinese,bool v2,std::ostream &out) {
    if (!pe.valid) return;
    if (json) {
        if (pdb.paths.size()==1) out << ",\"pdb_path\":\"" << cli_json_escape(pdb.paths.front()) << '"';
        if (pdb.paths.size()>1) {
            out << ",\"pdb_paths\":[";
            for (std::size_t i=0;i<pdb.paths.size();++i)
                out << (i ? ",\"" : "\"") << cli_json_escape(pdb.paths[i]) << '"';
            out << ']';
        }
        if (pdb.distinct) out << ",\"pdb_multiple\":true";
        if (pdb.incomplete) out << ",\"pdb_incomplete\":true";
    } else {
        for (auto path:pdb.paths) out << "  PDB " << path;
        if (pdb.distinct && pdb.paths.size()<2)
            out << (chinese ? "  PDB 多条标识" : "  multiple PDB identities");
        if (pdb.incomplete) out << (chinese ? "  PDB 记录不完整" : "  incomplete PDB records");
    }
    unsigned count=0;
    for (const auto &s:pe.sections) {
        if (!(s.characteristics&0x20000000u) || s.rva>=pe.image_size) continue;
        const auto actual=s.file_bytes(bytes);
        const auto declared=std::min(s.virtual_bytes(),pe.image_size-s.rva);
        if (actual>=declared) continue;
        const auto name=pe_section_label(s);
        const auto rva=s.rva+actual;
        if (json) {
            out << (count ? "," : ",\"unbacked_code\":[") << "{\"section\":\""
                      << cli_json_escape(name) << "\",\"rva\":" << address_value(rva,v2)
                      << (v2 ? ",\"at\":\""+hex_address(rva)+"\"" : "")
                      << ",\"bytes\":" << declared-actual << ",\"reason\":\"" << s.missing_reason(actual) << "\"}";
        } else if (count<4) {
            out << "  " << name << " +0x" << std::hex << rva << std::dec
                      << (chinese ? " 无文件内容 (" : " no file bytes (") << s.missing_reason(actual) << ')';
        }
        ++count;
    }
    if (json && count) out << ']';
    if (!json && count>4) out << "  +" << count-4;
}

void print_modules(std::span<const std::uint8_t> data,bool json,std::uint32_t limit,std::uint32_t skip,bool v2) {
    if (!minidump_file(data)) throw std::invalid_argument("--header=modules requires a Windows minidump");
    const auto page=dump_module_page(data,skip,limit);
    if (json) std::cout << "{\"format\":\"MDMP\",\"modules\":" << page.total << ",\"items\":[";
    for (std::size_t i=0;i<page.entries.size();++i) {
        const auto &m=page.entries[i];
        if (json) {
            if (i) std::cout << ',';
            std::cout << "{\"module\":\"" << cli_json_escape(m.name) << "\",\"image_base\":"
                      << address_value(m.base,v2)
                      << (v2 ? ",\"at\":\"va:"+hex_address(m.base)+"\"" : "") << ",\"image_size\":" << m.size << '}';
        } else {
            std::cout << "0x" << std::hex << m.base << std::dec << "  " << m.name << '\n';
        }
    }
    const auto next=std::uint64_t(skip)+page.entries.size();
    if (json) {
        std::cout << ']';
        if (v2) finish_header(std::cout,next<page.total,next);
        else if (next<page.total) std::cout << ",\"next_skip\":" << next;
        std::cout << "}\n";
    } else if (next<page.total) std::cout << "continue --native-skip=" << next << '\n';
}

void print_header(std::span<const std::uint8_t> data, bool json, bool chinese, std::string_view module,
                  std::uint32_t path_limit,std::uint32_t path_skip,bool v2,std::ostream &out) {
    const bool dump=minidump_file(data);
    if (!dump && !module.empty()) throw std::invalid_argument("--module requires a Windows minidump");
    const auto selected=dump ? read_dump_module(data,module) : DumpModule{};
    const auto hint = dfa::probe_preflight_header(data.first(std::min(data.size(),dfa::kPreflightPrefixBytes)),data.size());
    const auto pe = dump ? read_dump_layout(data,selected) :
                    data.size() >= 2 && data[0]=='M' && data[1]=='Z' ? dfa::read_pe_layout(data) : dfa::PeInfo{};
    const PdbMetadata pdb(data,pe);
    std::optional<EmbeddedPaths> paths;
    if (path_limit) paths.emplace(data,dump ? &selected : nullptr,pdb.paths,path_limit,path_skip);
    const auto format = dump ? std::string("MDMP") : pe.valid ? std::string("PE") : hint.type_hint.empty() ? std::string("unknown") : std::string(hint.type_hint);
    const bool weak_hint = !pe.valid && !hint.type_hint.empty() &&
        (hint.confidence=="low" || (hint.format==dfa::PreflightFormat::Wasm &&
         (data.size()<8 || data[4]!=1 || data[5] || data[6] || data[7])));
    std::string machine;
    std::string_view address_kind;
    std::uint64_t entry=0;
    auto read_int = [&](std::size_t pos,unsigned count,bool little) {
        std::uint64_t value=0;
        for (unsigned j=0;j<count;++j)
            value |= std::uint64_t(data[pos+j]) << ((little ? j : count-1-j)*8);
        return value;
    };
    if (pe.valid) {
        machine=pe_machine_name(pe.machine);
        entry=pe.entry_rva;
        if (entry) address_kind="entry_rva";
    } else if (hint.format==dfa::PreflightFormat::ELF && hint.type_hint=="ELF" &&
               data.size() >= (data[4]==2 ? 64u : 52u)) {
        machine=elf_machine_name(static_cast<std::uint16_t>(read_int(18,2,data[5]==1)));
        entry=read_int(24,data[4]==2 ? 8 : 4,data[5]==1);
        if (entry) address_kind="entry_va";
    } else if (hint.format==dfa::PreflightFormat::MachO && data.size()>=28) {
        const auto magic=read_int(0,4,true);
        const bool little=magic==0xfeedface || magic==0xfeedfacf;
        if (little || magic==0xcefaedfe || magic==0xcffaedfe) {
            machine=macho_cpu_name(static_cast<std::int32_t>(read_int(4,4,little)));
            const std::size_t header=magic==0xfeedfacf || magic==0xcffaedfe ? 32 : 28;
            const auto length=read_int(20,4,little);
            if (header<=data.size() && length<=data.size()-header && length<=dfa::kPreflightPrefixBytes) {
                const auto stop=header+length;
                std::size_t pos=header;
                for (auto count=read_int(16,4,little); count && stop-pos>=8; --count) {
                    const auto cmd=read_int(pos,4,little), size=read_int(pos+4,4,little);
                    if (size<8 || size>stop-pos) break;
                    if (cmd==0x80000028 && size>=24 && read_int(pos+8,8,little)<data.size()) {
                        address_kind="entry_file_offset"; entry=read_int(pos+8,8,little); break;
                    }
                    pos+=static_cast<std::size_t>(size);
                }
            }
        }
    }
    if (json) {
        out << "{\"format\":\"" << cli_json_escape(format) << "\",\"bytes\":" << data.size();
        if (weak_hint)
            out << ",\"confidence\":\"low\"";
        if (dump) {
            out << ",\"module\":\"" << cli_json_escape(selected.name) << "\",\"modules\":" << selected.total
                      << ",\"image_base\":" << address_value(selected.base,v2) << ",\"image_size\":" << selected.size
                      << ",\"captured_bytes\":" << selected.captured;
            if (!pe.valid) out << ",\"missing\":\"" << cli_json_escape(pe.error) << '"';
        }
        if (v2) {
            if (machine=="x64" || machine=="x86-64") machine="x86_64";
            if (machine=="ARM64" || machine=="AArch64") machine="arm64";
        }
        if (!machine.empty()) out << ",\"machine\":\"" << cli_json_escape(machine) << "\"";
        if (!address_kind.empty()) out << ",\"" << address_kind << "\":" << address_value(entry,v2);
        if (v2 && !address_kind.empty()) {
            const auto prefix=address_kind=="entry_va" ? "va:" : address_kind=="entry_file_offset" ? "off:" : "";
            out<<",\"at\":\""<<prefix<<hex_address(entry)<<'"';
        }
        pe_metadata(pe,data.size(),pdb,json,chinese,v2,out);
        if (paths) {
            out << ",\"paths\":[";
            for (std::size_t i=0;i<paths->items.size();++i) {
                if (i) out << ',';
                const auto &item=paths->items[i];
                out << "{\"offset\":" << address_value(item.offset,v2)
                          << (v2 ? ",\"at\":\"off:"+hex_address(item.offset)+"\"" : "")
                          << ",\"encoding\":\"" << (item.wide ? "utf16le" : "utf8")
                          << "\",\"path\":\"" << cli_json_escape(item.text) << "\"}";
            }
            out << ']';
            if (!v2 && paths->more) out << ",\"next_skip\":" << std::uint64_t(path_skip)+path_limit;
        }
        if (v2) finish_header(out,paths && paths->more,std::uint64_t(path_skip)+path_limit,{
            weak_hint ? "low-confidence format" : "",
            dump && !pe.valid ? "missing PE header" : "",
            pdb.incomplete ? "incomplete PDB records" : ""});
        out << "}\n";
    } else {
        out << (chinese ? header_label_zh(format) : std::string_view(format)) << "  " << data.size() << (chinese ? " 字节" : " bytes");
        if (weak_hint) out << (chinese ? "（候选）" : " (candidate)");
        if (dump) {
            out << "  " << selected.name << "  0x" << std::hex << selected.base << std::dec
                      << "  " << selected.captured << '/' << selected.size << (chinese ? " 字节已采集" : " captured");
            if (selected.total>1) out << "  #" << selected.index+1 << '/' << selected.total;
            if (!pe.valid) out << "  " << pe.error;
        }
        if (!machine.empty()) out << "  " << machine;
        if (!address_kind.empty()) out << "  " << (chinese ? header_label_zh(address_kind) : address_kind)
                                             << " 0x" << std::hex << entry << std::dec;
        pe_metadata(pe,data.size(),pdb,json,chinese,v2,out);
        out << '\n';
        if (paths) {
            for (const auto &item:paths->items)
                out << "off:0x" << std::hex << item.offset << std::dec
                          << (item.wide ? "  utf16le  " : "  ") << item.text << '\n';
            if (paths->more)
                out << "continue --native-skip=" << std::uint64_t(path_skip)+path_limit << '\n';
        }
    }
}
} // namespace dfa::cli
