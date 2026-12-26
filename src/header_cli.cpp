#include "archive_cli.hpp"
#include "embedded_paths.hpp"
#include "cli_output.hpp"
#include "dfa/pe.hpp"
#include "dfa/minidump.hpp"
#include "dfa/zip_name.hpp"
#include "dfa/preflight.hpp"
#include <sstream>
namespace dfa::cli {
static std::string_view header_label_zh(std::string_view label) {
    static constexpr std::pair<std::string_view,std::string_view> labels[] = {
        {"unknown", "未知格式"}, {"script", "脚本"}, {"JavaScript-like script", "类 JavaScript 脚本"},
        {"ZIP/container", "ZIP 容器"}, {"PE executable", "PE 可执行文件"}, {"MZ/DOS-like", "类 MZ/DOS 格式"},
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

static std::string_view validated_path(std::span<const std::uint8_t> data,const PeInfo &pe) {
    const auto cv=read_pe_codeview(data,pe);
    if (cv && !cv->path.empty() && cv->path.size()<=2048 && zip_detail::valid_utf8(cv->path) &&
        std::none_of(cv->path.begin(),cv->path.end(),[](unsigned char c){return c<32 || c==127;})) {
        return cv->path;
    }
    return {};
}

static void pe_metadata(const PeInfo &pe,std::size_t bytes,std::string_view pdb,bool json,bool chinese) {
    if (!pe.valid) return;
    if (!pdb.empty()) {
        if (json) std::cout << ",\"pdb_path\":\"" << cli_json_escape(pdb) << '"';
        else std::cout << "  PDB " << pdb;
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
            std::cout << (count ? "," : ",\"unbacked_code\":[") << "{\"section\":\""
                      << cli_json_escape(name) << "\",\"rva\":" << rva
                      << ",\"bytes\":" << declared-actual << ",\"reason\":\"" << s.missing_reason(actual) << "\"}";
        } else if (count<4) {
            std::cout << "  " << name << " +0x" << std::hex << rva << std::dec
                      << (chinese ? " 无文件内容 (" : " no file bytes (") << s.missing_reason(actual) << ')';
        }
        ++count;
    }
    if (json && count) std::cout << ']';
    if (!json && count>4) std::cout << "  +" << count-4;
}

void print_modules(std::span<const std::uint8_t> data,bool json,std::uint32_t limit,std::uint32_t skip) {
    if (!minidump_file(data)) throw std::invalid_argument("--header=modules requires a Windows minidump");
    const auto page=dump_module_page(data,skip,limit);
    if (json) std::cout << "{\"format\":\"MDMP\",\"modules\":" << page.total << ",\"items\":[";
    for (std::size_t i=0;i<page.entries.size();++i) {
        const auto &m=page.entries[i];
        if (json) {
            if (i) std::cout << ',';
            std::cout << "{\"module\":\"" << cli_json_escape(m.name) << "\",\"image_base\":"
                      << m.base << ",\"image_size\":" << m.size << '}';
        } else {
            std::cout << "0x" << std::hex << m.base << std::dec << "  " << m.name << '\n';
        }
    }
    const auto next=std::uint64_t(skip)+page.entries.size();
    if (json) {
        std::cout << ']';
        if (next<page.total) std::cout << ",\"next_skip\":" << next;
        std::cout << "}\n";
    } else if (next<page.total) std::cout << "continue --native-skip=" << next << '\n';
}

void print_header(std::span<const std::uint8_t> data, bool json, bool chinese, std::string_view module,
                  std::uint32_t path_limit,std::uint32_t path_skip) {
    const bool dump=minidump_file(data);
    if (!dump && !module.empty()) throw std::invalid_argument("--module requires a Windows minidump");
    const auto selected=dump ? read_dump_module(data,module) : DumpModule{};
    const auto hint = dfa::probe_preflight_header(data.first(std::min(data.size(),dfa::kPreflightPrefixBytes)),data.size());
    const auto pe = dump ? read_dump_layout(data,selected) :
                    data.size() >= 2 && data[0]=='M' && data[1]=='Z' ? dfa::read_pe_layout(data) : dfa::PeInfo{};
    const auto pdb=validated_path(data,pe);
    std::optional<EmbeddedPaths> paths;
    if (path_limit) paths.emplace(data,dump ? &selected : nullptr,pdb,path_limit,path_skip);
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
        std::cout << "{\"format\":\"" << cli_json_escape(format) << "\",\"bytes\":" << data.size();
        if (weak_hint)
            std::cout << ",\"confidence\":\"low\"";
        if (dump) {
            std::cout << ",\"module\":\"" << cli_json_escape(selected.name) << "\",\"modules\":" << selected.total
                      << ",\"image_base\":" << selected.base << ",\"image_size\":" << selected.size
                      << ",\"captured_bytes\":" << selected.captured;
            if (!pe.valid) std::cout << ",\"missing\":\"" << cli_json_escape(pe.error) << '"';
        }
        if (!machine.empty()) std::cout << ",\"machine\":\"" << cli_json_escape(machine) << "\"";
        if (!address_kind.empty()) std::cout << ",\"" << address_kind << "\":" << entry;
        pe_metadata(pe,data.size(),pdb,json,chinese);
        if (paths) {
            std::cout << ",\"paths\":[";
            for (std::size_t i=0;i<paths->items.size();++i) {
                if (i) std::cout << ',';
                const auto &item=paths->items[i];
                std::cout << "{\"offset\":" << item.offset
                          << ",\"encoding\":\"" << (item.wide ? "utf16le" : "utf8")
                          << "\",\"path\":\"" << cli_json_escape(item.text) << "\"}";
            }
            std::cout << ']';
            if (paths->more) std::cout << ",\"next_skip\":" << std::uint64_t(path_skip)+path_limit;
        }
        std::cout << "}\n";
    } else {
        std::cout << (chinese ? header_label_zh(format) : std::string_view(format)) << "  " << data.size() << (chinese ? " 字节" : " bytes");
        if (weak_hint) std::cout << (chinese ? "（候选）" : " (candidate)");
        if (dump) {
            std::cout << "  " << selected.name << "  0x" << std::hex << selected.base << std::dec
                      << "  " << selected.captured << '/' << selected.size << (chinese ? " 字节已采集" : " captured");
            if (selected.total>1) std::cout << "  #" << selected.index+1 << '/' << selected.total;
            if (!pe.valid) std::cout << "  " << pe.error;
        }
        if (!machine.empty()) std::cout << "  " << machine;
        if (!address_kind.empty()) std::cout << "  " << (chinese ? header_label_zh(address_kind) : address_kind)
                                             << " 0x" << std::hex << entry << std::dec;
        pe_metadata(pe,data.size(),pdb,json,chinese);
        std::cout << '\n';
        if (paths) {
            for (const auto &item:paths->items)
                std::cout << "off:0x" << std::hex << item.offset << std::dec
                          << (item.wide ? "  utf16le  " : "  ") << item.text << '\n';
            if (paths->more)
                std::cout << "continue --native-skip=" << std::uint64_t(path_skip)+path_limit << '\n';
        }
    }
}
} // namespace dfa::cli
