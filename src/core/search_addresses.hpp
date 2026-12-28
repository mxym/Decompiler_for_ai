#pragma once
#include "native_image.hpp"
#include "dfa/utf8.hpp"
#include <algorithm>
#include <optional>
#include <string_view>
#include <vector>

namespace dfa::search_detail {
// Built only for files with a hit. Each index describes non-ambiguous
// spans in one coordinate system. Searching an overlap must not pick a
// winner just because its section was listed first. A nested overlap
// also must not hide the rest of the outer section.
class HitLocations {
    class Ranges {
        struct Edge { std::uint64_t at; unsigned id; int delta; };
        std::vector<Edge> edges;
        std::size_t current=0;
    public:
        void add(std::uint64_t start,std::uint32_t n,unsigned id) {
            if (!n) return;
            edges.push_back({start,id,1});
            edges.push_back({start+n,id,-1});
        }
        void finish() {
            if (!std::is_sorted(edges.begin(),edges.end(),less)) std::sort(edges.begin(),edges.end(),less);
            // Each ID toggles at the two ends. Only read the XOR when a
            // single interval is live, including after a nested overlap.
            int count=0;
            unsigned id=0;
            std::size_t used=0;
            for (std::size_t i=0;i<edges.size();) {
                const auto start=edges[i].at;
                do {
                    count+=edges[i].delta;
                    id^=edges[i++].id;
                } while (i<edges.size() && edges[i].at==start);
                edges[used++]={start,count==1 ? id : UINT32_MAX,0};
            }
            edges.resize(used);
        }
        unsigned find(std::uint64_t at,std::size_t n) {
            if (edges.empty()) return UINT32_MAX;
            if (current+1>=edges.size() || at<edges[current].at || at>=edges[current+1].at) {
                const auto it=std::upper_bound(edges.begin(),edges.end(),at,
                    [](auto pos,const Edge &e) { return pos<e.at; });
                if (it==edges.begin() || it==edges.end()) return UINT32_MAX;
                current=static_cast<std::size_t>(it-edges.begin()-1);
            }
            return n<=edges[current+1].at-at ? edges[current].id : UINT32_MAX;
        }
    private:
        static bool less(const Edge &a,const Edge &b) { return a.at<b.at; }
    };
    const native::Image &image;
    Ranges raw,loaded,names;
    static std::string_view label(std::string_view name) {
        if (name.empty() || name.size()>256 || !valid_utf8(name) ||
            std::any_of(name.begin(),name.end(),[](unsigned char c){return c<32 || c==127;})) return {};
        return name;
    }
public:
    struct Location {
        std::uint32_t rva;
        std::uint64_t va;
        std::string_view name;
        bool segment;
    };
    explicit HitLocations(const native::Image &input,bool captured) : image(input) {
        if (captured) return; // The search cursor already carries an RVA.
        if (image.dump) {
            const auto &ranges=image.dump->ranges;
            for (unsigned i=0;i<ranges.size();++i) raw.add(ranges[i].offset,ranges[i].size,i);
            raw.finish();
            return;
        }
        for (unsigned i=0;i<image.pe.sections.size();++i) {
            const auto &s=image.pe.sections[i];
            const auto n=s.file_bytes(image.bytes.size());
            raw.add(s.raw_offset,n,i);
            loaded.add(s.rva,s.virtual_bytes(),i);
        }
        raw.finish();
        loaded.finish();
        if (image.symbols) {
            const auto &sections=image.symbols->sections;
            for (unsigned i=0;i<sections.size();++i) names.add(sections[i].rva,sections[i].size,i);
            names.finish();
        }
    }
    std::optional<Location> find(std::uint64_t offset,std::size_t n,std::optional<std::uint32_t> captured) {
        const PeSection *section=nullptr;
        std::uint64_t rva;
        if (image.dump) {
            if (captured) rva=*captured;
            else {
                const auto id=raw.find(offset,n);
                if (id==UINT32_MAX) return {};
                const auto &part=image.dump->ranges[id];
                rva=part.rva+(offset-part.offset);
            }
            section=image.dump_section_at(static_cast<std::uint32_t>(rva),n);
        } else {
            const auto id=raw.find(offset,n);
            if (id==UINT32_MAX) return {};
            section=&image.pe.sections[id];
            rva=std::uint64_t(section->rva)+(offset-section->raw_offset);
            if (loaded.find(rva,n)!=id) return {};
        }
        if (!n || rva>=image.pe.image_size || n>image.pe.image_size-rva ||
            image.pe.image_base>UINT64_MAX-(rva+n-1))
            return {};
        Location result{static_cast<std::uint32_t>(rva),image.pe.image_base+rva,{},false};
        if (image.symbols) {
            const auto id=names.find(rva,n);
            if (id!=UINT32_MAX) result.name=label(image.symbols->sections[id].name);
            if (!result.name.empty()) return result;
            result.segment=true;
        }
        if (section) result.name=label(section->name);
        return result;
    }
};
} // namespace dfa::search_detail
