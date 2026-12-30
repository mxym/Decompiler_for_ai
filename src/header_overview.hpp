#pragma once
#include "header_entropy.hpp"
#include "header_pe_links.hpp"
#include "lifecycle_roots.hpp"
#include <cstring>

namespace dfa::cli {
class HeaderOverview {
    using Bytes=std::span<const std::uint8_t>;
    using View=std::string_view;
    const native::Image &image;
    const PeSection *ep=nullptr;
    std::uint64_t overlay=0,imports=0;
    unsigned rwx=0;
    bool damaged=false,sectionless=false,packed=false,zip=false,pyinstaller=false,node=false;
    std::string_view pdb_status;
    PeFileTail file_tail;
    std::optional<HeaderEntropy> entropy;
    std::optional<HeaderPeLinks> links;
    static std::string permissions(const PeSection &s) {
        std::string result="---";
        if (s.characteristics&0x40000000u) result[0]='r';
        if (s.characteristics&0x80000000u) result[1]='w';
        if (s.characteristics&0x20000000u) result[2]='x';
        return result;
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
            else if (count>HeaderBudget::max_section_headers) { incomplete_tail=true; return; }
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
        if (!damaged && end<b.size()) file_tail.overlay[0]={end,b.size()-end};
        incomplete_tail|=damaged;
    }
    void markers(Bytes data,PeFileRange range) {
        if (!range.size) return;
        const auto b=data.subspan(range.offset,range.size);
        const auto n=std::min(b.size(),HeaderBudget::marker_bytes);
        const View prefix(reinterpret_cast<const char *>(b.data()),n);
        const View tail(reinterpret_cast<const char *>(b.data()+b.size()-n),n);
        zip|=prefix.find("PK\x03\x04")!=View::npos && tail.find("PK\x05\x06")!=View::npos;
        constexpr View cookie="MEI\x0c\x0b\x0a\x0b\x0e";
        for (const auto bytes:{88u,24u})
            if (n>=bytes && tail.substr(n-bytes).starts_with(cookie)) pyinstaller=true;
        node|=prefix.find("NODE_SEA_FUSE_")!=View::npos && prefix.find("NODE_SEA_BLOB")!=View::npos;
    }
    static View certificate_status(PeCertificateStatus status) {
        switch (status) {
        case PeCertificateStatus::Absent: return {};
        case PeCertificateStatus::Unverified: return "unverified";
        case PeCertificateStatus::Malformed: return "malformed";
        case PeCertificateStatus::OutOfBounds: return "out_of_bounds";
        case PeCertificateStatus::OverlapsImage: return "overlaps_image";
        case PeCertificateStatus::Budget: return "budget";
        }
        return {};
    }
    void print_tail(std::ostream &out,bool json) const {
        const auto status=certificate_status(file_tail.certificate);
        if (json) {
            out<<",\"overlay_ranges\":[";
            bool shown=false;
            for (const auto &[offset,size]:file_tail.overlay) {
                if (!size) continue;
                out<<(shown ? "," : "")<<"{\"at\":\"off:"<<hex_address(offset)<<"\",\"bytes\":"<<size<<'}';
                shown=true;
            }
            out<<']';
            if (!status.empty()) {
                out<<",\"certificate_table\":{\"at\":\"off:"<<hex_address(image.pe.certificate.offset)
                   <<"\",\"bytes\":"<<image.pe.certificate.size<<",\"status\":\""<<status<<'"';
                if (file_tail.certificate==PeCertificateStatus::Unverified)
                    out<<",\"entries\":"<<file_tail.certificate_entries;
                out<<'}';
            }
        } else if (!status.empty()) {
            out<<"  certificate="<<status<<" off:"<<hex_address(image.pe.certificate.offset)
               <<" +"<<image.pe.certificate.size;
        }
    }
public:
    bool partial_roots=false;
    bool incomplete_pdb=false;
    bool incomplete_tail=false;
    bool incomplete_links() const { return links && !links->complete; }
    explicit HeaderOverview(const native::Image &input,bool bad_cv,bool full):image(input) {
        const auto b=image.bytes;
        const auto &pe=image.pe;
        if (image.is_elf()) {
            elf_extent(b);
            imports=image.symbols->imported(image).size();
        } else {
            if (!image.dump) {
                file_tail=read_pe_file_tail(b,pe);
                incomplete_tail=file_tail.certificate!=PeCertificateStatus::Absent &&
                                file_tail.certificate!=PeCertificateStatus::Unverified;
            }
            links.emplace(image,full);
            imports=links->imports;
            using Pdb=native::PdbTypes;
            auto status=bad_cv ? Pdb::Status::Incomplete : Pdb::Status::Missing;
            if (const auto *local=image.local_pdb()) status=local->status();
            incomplete_pdb=bad_cv || status==Pdb::Status::Incomplete;
            pdb_status=Pdb::status_name(incomplete_pdb ? Pdb::Status::Incomplete : status);
        }
        for (const auto &range:file_tail.overlay) {
            overlay+=range.size;
            markers(b,range);
        }
        entropy.emplace(image,file_tail.overlay,full);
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
    void print(std::ostream &out,bool json,bool full) const {
        const auto &roots=native::lifecycle_roots(image).entries;
        const auto h=HeaderEntropy::format(entropy->global);
        if (json) {
            if (!pdb_status.empty()) out<<",\"pdb_status\":\""<<pdb_status<<'"';
            out<<",\"triage\":{\"entropy\":"<<h<<",\"sample_bytes\":"
               <<entropy->global_samples
               <<",\"rwx_sections\":"<<rwx<<",\"imports\":"<<imports<<",\"overlay_bytes\":"<<overlay;
            if (ep) out<<",\"entry_section\":\""<<cli_json_escape(ep->name)
                       <<"\",\"entry_permissions\":\""<<permissions(*ep)<<'"';
            print_tail(out,json);
            entropy->print(image,out,json,full);
            if (links) links->print(out,json,full);
            out<<",\"flags\":[";
        } else {
            out<<"  H="<<h<<"  RWX="<<rwx<<"  imports="<<imports;
            if (!pdb_status.empty()) out<<"  PDB="<<pdb_status;
            if (ep) out<<"  EP="<<ep->name<<'('<<permissions(*ep)<<')';
            if (overlay) out<<"  overlay="<<overlay;
            print_tail(out,json);
            entropy->print(image,out,json,false);
            if (links) links->print(out,json,false);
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
        else if (full) {
            entropy->print_windows(image,out,json);
            if (links) links->print_details(out,json);
        }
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
