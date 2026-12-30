#pragma once

#include "native_function.hpp"
#include <algorithm>
#include <utility>

namespace dfa::native {
// Rewrite only the compact view. Input positions keep their original
// IDs until consumed, so deferred conditions and inline actions can
// still refer to later rows. Identity passes allocate no index.
struct CompactRows {
    FunctionBody &body;
    std::vector<std::size_t> &ids=body.compact_rows;
    const std::size_t size=body.view_size(true);
    std::size_t kept=0;
    bool assembly_changed=false;

    std::size_t id_at(std::size_t pos) const {return ids.empty() ? pos : ids[pos];}
    void materialize() {
        if (!ids.empty()) return;
        ids.resize(size);
        for (std::size_t i=0;i<size;++i) ids[i]=i;
    }
    void keep(std::size_t id) {
        if (kept!=id && ids.empty()) materialize();
        if (!ids.empty()) ids[kept]=id;
        ++kept;
    }
    std::size_t add(BodyRow &&row) {
        body.alternatives.push_back(std::move(row));
        return body.rows.size()+body.alternatives.size()-1;
    }
    void replace(std::size_t pos,BodyRow &&row) {
        materialize();
        ids[pos]=add(std::move(row));
    }
    void emit(BodyRow &&row) {replace(kept++,std::move(row));}
    // Packed MOVs already span their contiguous instruction rows.
    // Only add the original IDs that carry extra evidence in that case.
    void sources(BodyRow &row,std::size_t first,std::size_t n,bool packed=false) const {
        if (!body.track_sources) return;
        for (std::size_t i=0;i<n;++i) {
            const auto id=id_at(first+i);
            if (!packed || body.compact_at(id).source_rows || body.compact_at(id).projected_calls)
                body.include_source(row,id);
        }
    }
    // Zero keeps this row intact. Otherwise the emitter has published
    // all output for the returned number of input rows.
    template<class Rewrite> void run(Rewrite rewrite) {
        for (std::size_t i=0;i<size;) {
            const auto id=id_at(i);
            if (const auto n=rewrite(i,id,body.compact_at(id))) {
                i+=n;
                if (kept!=i) materialize();
            } else {
                keep(id);
                ++i;
            }
        }
        if (!ids.empty()) ids.resize(kept);
        if (!assembly_changed) return;
        const auto raw=[](const BodyRow &r){return r.kind==BodyRowKind::Assembly || r.short_assembly();};
        body.compact_assembly=std::ranges::any_of(ids,[&](auto id) {
            const auto &row=body.compact_at(id);
            return raw(row) || (row.has_action() && raw(body.compact_at(row.inline_action-1)));
        });
    }
};

}
