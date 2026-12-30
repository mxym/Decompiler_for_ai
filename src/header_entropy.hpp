#pragma once

#include "cli_protocol.hpp"
#include "header_budget.hpp"
#include "native_image.hpp"
#include <array>
#include <cmath>
#include <iomanip>
#include <sstream>

namespace dfa::cli {
class HeaderEntropy {
    using Bytes=std::span<const std::uint8_t>;
    struct Region {
        PeFileRange file;
        const PeSection *section;
        std::uint64_t windows;
    };
    struct Window {
        PeFileRange file;
        const PeSection *section;
        double entropy;
    };
    std::vector<Window> high;
    std::uint64_t available=0,examined=0,high_count=0;
    double peak=0;

    static double histogram(Bytes b,std::size_t samples) {
        if (!samples) return 0;
        std::array<std::size_t,256> counts{};
        const auto stride=b.size()/samples;
        const auto remainder=b.size()%samples;
        for (std::size_t i=0;i<samples;++i) ++counts[b[i*stride+i*remainder/samples]];
        double h=0;
        for (auto count:counts) if (count) {
            const auto p=double(count)/double(samples);
            h-=p*std::log2(p);
        }
        return h;
    }
    static bool preferred(const Window &a,const Window &b) {
        return a.entropy!=b.entropy ? a.entropy>b.entropy : a.file.offset<b.file.offset;
    }
    void add(Window window) {
        const auto overlaps=[&](const Window &other) {
            return window.file.offset<other.file.offset+other.file.size &&
                   other.file.offset<window.file.offset+window.file.size;
        };
        for (const auto &other:high)
            if (overlaps(other) && !preferred(window,other)) return;
        std::erase_if(high,overlaps);
        high.insert(std::lower_bound(high.begin(),high.end(),window,preferred),window);
        if (high.size()>HeaderBudget::visible_windows) high.pop_back();
    }

public:
    std::size_t global_samples=0;
    double global=0;

    HeaderEntropy(const native::Image &image,std::span<const PeFileRange> overlay,bool full) {
        const auto b=image.bytes;
        global_samples=std::min(b.size(),HeaderBudget::entropy_bytes);
        global=histogram(b,global_samples);
        if (image.dump) return;
        std::vector<Region> regions;
        const auto region=[&](PeFileRange file,const PeSection *section=nullptr) {
            if (file.size<HeaderBudget::entropy_min_bytes) return;
            const auto width=std::min<std::uint64_t>(file.size,HeaderBudget::entropy_window_bytes);
            const auto step=HeaderBudget::entropy_stride_bytes;
            const auto windows=1+(file.size-width+step-1)/step;
            regions.push_back({file,section,windows});
            available+=windows;
        };
        for (const auto &s:image.pe.sections)
            if (s.raw_offset<b.size()) region({s.raw_offset,std::min<std::uint64_t>(s.raw_size,b.size()-s.raw_offset)},&s);
        for (const auto &range:overlay) region(range);
        std::ranges::stable_sort(regions,{},[](const Region &r){return r.file.offset;});
        examined=std::min<std::uint64_t>(available,HeaderBudget::entropy_windows);
        std::uint64_t first=0;
        auto current=regions.begin();
        const auto gap=examined>1 ? (available-1)/(examined-1) : 0;
        const auto remainder=examined>1 ? (available-1)%(examined-1) : 0;
        for (std::uint64_t i=0;i<examined;++i) {
            const auto index=examined>1 ? i*gap+i*remainder/(examined-1) : 0;
            while (index-first>=current->windows) {
                first+=current->windows;
                ++current;
            }
            const auto size=std::min<std::uint64_t>(current->file.size,HeaderBudget::entropy_window_bytes);
            const auto delta=std::min(current->file.size-size,(index-first)*HeaderBudget::entropy_stride_bytes);
            const auto offset=current->file.offset+delta;
            const auto h=histogram(b.subspan(offset,size),static_cast<std::size_t>(size));
            peak=std::max(peak,h);
            if (h>=HeaderBudget::high_entropy) {
                ++high_count;
                if (full) add({{offset,size},current->section,h});
            }
        }
    }
    static std::string format(double value) {
        std::ostringstream out;
        out<<std::fixed<<std::setprecision(3)<<value;
        return out.str();
    }
    void print(const native::Image &image,std::ostream &out,bool json,bool full) const {
        if (json) {
            if (!full && !examined) return;
            out<<",\"local_entropy\":{\"high_window_count\":"<<high_count;
            if (examined) out<<",\"peak_entropy\":"<<format(peak);
            if (full) out<<",\"threshold\":"<<HeaderBudget::high_entropy;
            if (full || examined<available)
                out<<",\"windows_examined\":"<<examined<<",\"windows_available\":"<<available;
            if (full) print_windows(image,out,json);
            out<<'}';
        } else {
            if (examined) out<<"  high_entropy_windows="<<high_count<<" peak="<<format(peak);
            if (examined<available) out<<"  local entropy sampled "<<examined<<'/'<<available<<" windows";
        }
    }
    void print_windows(const native::Image &image,std::ostream &out,bool json) const {
        if (json) out<<",\"high_windows\":[";
        for (const auto &window:high) {
            const auto [offset,size]=window.file;
            const auto at="off:"+hex_address(offset);
            const auto region=window.section ? pe_section_label(*window.section) : "overlay";
            if (json) {
                out<<(&window==high.data() ? "" : ",")<<"{\"at\":\""<<at<<"\",\"bytes\":"<<size
                   <<",\"entropy\":"<<format(window.entropy)<<",\"region\":\""<<cli_json_escape(region)<<'"';
                if (window.section) {
                    const auto first=image.from_offset(offset),last=image.from_offset(offset+size-1);
                    if (first && last && *last>=*first && *last-*first==size-1 && image.at(*first).size()>=size)
                        out<<",\"rva\":\""<<hex_address(*first)<<'"';
                }
                out<<'}';
            } else out<<"\n  H="<<format(window.entropy)<<"  "<<at<<" +"<<size<<"  "<<region;
        }
        if (json) out<<']';
    }
};
} // namespace dfa::cli
