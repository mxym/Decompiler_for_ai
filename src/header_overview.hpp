#pragma once
#include "cli_protocol.hpp"
#include "native_image.hpp"
#include "lifecycle_roots.hpp"
#include <cmath>
#include <cstring>
#include <iomanip>

namespace dfa::cli {
// Bound header work independently of file size. Sample uniformly over
// the file, scan only overlay edges for markers, cap root previews.
struct HeaderBudget {
    static constexpr std::size_t entropy_bytes=1u<<20;
    static constexpr std::size_t marker_bytes=128u<<10; // ZIP EOCD and a maximum comment
    static constexpr std::size_t visible_roots=64;
    static constexpr unsigned max_section_headers=65536;
};

class HeaderOverview {
    using Bytes=std::span<const std::uint8_t>;
    using View=std::string_view;
    const native::Image &image;
    const PeSection *ep=nullptr;
    std::uint64_t overlay=0,imports=0;
    unsigned rwx=0;
    bool damaged=false,sectionless=false,packed=false,zip=false,pyinstaller=false,node=false;
    std::string_view pdb_status;
    double entropy=0;
    static std::string permissions(const PeSection &s) {
        std::string result="---";
        if (s.characteristics&0x40000000u) result[0]='r';
        if (s.characteristics&0x80000000u) result[1]='w';
        if (s.characteristics&0x20000000u) result[2]='x';
        return result;
    }
    static double sample(Bytes b) {
        if (b.empty()) return 0;
        const auto n=std::min(b.size(),HeaderBudget::entropy_bytes);
        std::array<std::size_t,256> counts{};
        const auto stride=b.size()/n;
        const auto extra=b.size()%n;
        for (std::size_t i=0;i<n;++i) ++counts[b[i*stride+i*extra/n]];
        double h=0;
        for (auto count:counts) if (count) {
            const auto p=double(count)/double(n);
            h-=p*std::log2(p);
        }
        return h;
    }
    // ELF64 little endian only. Treat a genuinely absent table as
    // sectionless. Extended section numbering is held in shdr[0].
    void elf_extent(Bytes b) {
        const auto field=[&](std::size_t offset,unsigned n=8) {
            std::uint64_t result=0;
            std::memcpy(&result,b.data()+offset,n);
            return result;
        };
        auto end=field(32)+field(54,2)*field(56,2);
        for (const auto &s:image.pe.sections)
            if (s.raw_size) end=std::max(end,s.raw_offset+s.raw_size);
        const auto sh=field(40),entsize=field(58,2);
        auto count=field(60,2),names=field(62,2);
        if (!sh) {
            sectionless=!count && !names;
            damaged=!sectionless;
        } else if (entsize<64 || sh>b.size() || entsize>b.size()-sh) damaged=true;
        else {
            if (!count) count=field(sh+32);
            if (names==0xffff) names=field(sh+40,4);
            if (!count || count>(b.size()-sh)/entsize || names>=count) damaged=true;
            else if (count>HeaderBudget::max_section_headers) return;
            else {
                end=std::max(end,sh+count*entsize);
                for (std::uint64_t i=1;i<count;++i) {
                    const auto row=sh+i*entsize;
                    if (field(row+4,4)==8) continue; // SHT_NOBITS
                    const auto offset=field(row+24),size=field(row+32);
                    if (offset>b.size() || size>b.size()-offset) {damaged=true;break;}
                    end=std::max(end,offset+size);
                }
            }
        }
        if (!damaged && end<b.size()) overlay=b.size()-end;
    }
    void markers(Bytes data) {
        if (!overlay || overlay>data.size()) return;
        const auto b=data.last(overlay);
        const auto n=std::min(b.size(),HeaderBudget::marker_bytes);
        const View prefix(reinterpret_cast<const char *>(b.data()),n);
        const View tail(reinterpret_cast<const char *>(b.data()+b.size()-n),n);
        zip=(prefix.find("PK\x03\x04")!=View::npos && tail.find("PK\x05\x06")!=View::npos);
        constexpr View cookie="MEI\x0c\x0b\x0a\x0b\x0e";
        for (const auto bytes:{88u,24u})
            if (n>=bytes && tail.substr(n-bytes).starts_with(cookie)) pyinstaller=true;
        node=prefix.find("NODE_SEA_FUSE_")!=View::npos && prefix.find("NODE_SEA_BLOB")!=View::npos;
    }
public:
    bool partial_roots=false;
    bool incomplete_pdb=false;
    explicit HeaderOverview(const native::Image &input,bool bad_cv):image(input) {
        const auto b=image.bytes;
        entropy=sample(b);
        const auto &pe=image.pe;
        if (image.is_elf()) {
            elf_extent(b);
            imports=image.symbols->imported(image).size();
        } else {
            overlay=image.dump ? 0 : pe.overlay_size;
            for (const auto &slots:image.pe_import_ranges()) imports+=slots.count;
            using Pdb=native::PdbTypes;
            auto status=bad_cv ? Pdb::Status::Incomplete : Pdb::Status::Missing;
            if (const auto *local=image.local_pdb()) status=local->status();
            incomplete_pdb=bad_cv || status==Pdb::Status::Incomplete;
            pdb_status=Pdb::status_name(incomplete_pdb ? Pdb::Status::Incomplete : status);
        }
        markers(b);
        for (const auto &s:pe.sections) {
            if (pe.entry_rva>=s.rva && pe.entry_rva-s.rva<s.virtual_bytes() && image.has_entry()) ep=&s;
            rwx+=permissions(s)=="rwx";
        }
        // Layout evidence only. Require separate writable expansion space
        // before a file-backed executable entry, not a section name or magic.
        if (ep && !image.dump && (ep->characteristics&0x20000000u) &&
            pe.entry_rva-ep->rva<ep->file_bytes(b.size())) {
            for (const auto &s:pe.sections) {
                if (s.rva>=ep->rva || !(s.characteristics&0x80000000u)) continue;
                if (image.is_elf()) {
                    packed|=(sectionless || damaged) && ep->raw_offset==s.raw_offset &&
                        s.raw_size && s.vsize>s.raw_size && ep->raw_size>s.raw_size;
                } else packed|=!s.raw_size && s.vsize && permissions(s)=="rwx" &&
                    (ep->characteristics&0x80000000u) && ep->rva-s.rva==s.vsize;
            }
        }
        const auto &roots=native::lifecycle_roots(image);
        partial_roots=!roots.complete || roots.entries.size()>HeaderBudget::visible_roots;
    }
    void print(std::ostream &out,bool json) const {
        const auto &roots=native::lifecycle_roots(image).entries;
        std::ostringstream h;
        h<<std::fixed<<std::setprecision(3)<<entropy;
        if (json) {
            if (!pdb_status.empty()) out<<",\"pdb_status\":\""<<pdb_status<<'"';
            out<<",\"triage\":{\"entropy\":"<<h.str()<<",\"sample_bytes\":"
               <<std::min(image.bytes.size(),HeaderBudget::entropy_bytes)
               <<",\"rwx_sections\":"<<rwx<<",\"imports\":"<<imports<<",\"overlay_bytes\":"<<overlay;
            if (ep) out<<",\"entry_section\":\""<<cli_json_escape(ep->name)
                       <<"\",\"entry_permissions\":\""<<permissions(*ep)<<'"';
            out<<",\"flags\":[";
        } else {
            out<<"  H="<<h.str()<<"  RWX="<<rwx<<"  imports="<<imports;
            if (!pdb_status.empty()) out<<"  PDB="<<pdb_status;
            if (ep) out<<"  EP="<<ep->name<<'('<<permissions(*ep)<<')';
            if (overlay) out<<"  overlay="<<overlay;
        }
        bool first=true;
        const auto flag=[&](bool show,View name) {
            if (!show) return;
            if (json) out<<(first ? "\"" : ",\"")<<name<<'"';
            else out<<"  "<<name;
            first=false;
        };
        flag(!imports,"no_imports");
        flag(image.pe.sections.empty(),"no_sections");
        flag(image.has_entry() && !ep,"entry_unmapped");
        flag(ep && !(ep->characteristics&0x20000000u),"entry_not_executable");
        flag(rwx,"rwx");
        flag(packed,"upx_like_layout");
        flag(damaged,"invalid_shdr");
        flag(sectionless,"no_shdr");
        flag(zip,"zip_overlay");
        flag(pyinstaller,"pyinstaller_cookie");
        flag(node,"node_sea_marker");
        if (json) out<<"]},\"lifecycle_count\":"<<roots.size()<<",\"lifecycle_roots\":[";
        for (std::size_t i=0;i<std::min(roots.size(),HeaderBudget::visible_roots);++i) {
            const auto &row=roots[i];
            const auto kind=native::lifecycle_source_name(row.source);
            if (json) {
                out<<(i ? "," : "")<<"{\"kind\":\""<<kind<<"\",\"at\":\""<<hex_address(row.rva)<<'"';
                if (row.slot) out<<",\"slot\":\""<<hex_address(*row.slot)<<'"';
                out<<'}';
            } else out<<"\n  "<<kind<<"  "<<hex_address(row.rva);
        }
        if (json) out<<']';
        else if (partial_roots) out<<"\n  incomplete lifecycle roots";
    }
};
} // namespace dfa::cli
