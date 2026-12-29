#include "native_image.hpp"
#include <numeric>

namespace dfa::native {
void NativeSymbols::add_name(std::uint32_t rva,std::string_view name) {
    if (!name.empty()) names.emplace_back(name,rva);
}

void NativeSymbols::add_slot(std::uint32_t rva,std::string_view name) {
    if (!name.empty()) slots.emplace_back(rva,name);
}

void NativeSymbols::add_function(std::uint32_t rva,std::uint32_t size,std::string_view name) {
    add_name(rva,name);
    ranges.emplace_back(rva,size && size<=UINT32_MAX-rva ? rva+size : 0);
}

const NativeSymbols &NativeSymbols::load(const Image &image) {
    std::call_once(once,[&] {
        reader(image,*this);
        if (!protected_frames.empty()) {
            // GCC can emit a throw-only cold FDE with no edge back to
            // the hot function. Keep the previous physical record as a
            // candidate. CFI and actual branches still have to agree.
            std::ranges::sort(protected_frames,{},&ElfEhFrame::record);
            for (std::size_t i=1;i<protected_frames.size();++i) {
                auto &cur=protected_frames[i];
                const auto &prev=protected_frames[i-1];
                if (prev.record_end==cur.record && prev.cie==cur.cie && prev.lsda!=cur.lsda &&
                    (i<2 || protected_frames[i-2].record!=prev.record) &&
                    (i+1==protected_frames.size() || protected_frames[i+1].record!=cur.record))
                    cur.previous=prev.begin;
            }
            std::ranges::sort(protected_frames,{},&ElfEhFrame::begin);
        }
        if (!protected_frames.empty() || large_frames) {
            // A lookup for one LSDA, or a complete xref root scan,
            // must not walk the ELF section table once per frame.
            lsda_limits.reserve(protected_frames.size()+2*sections.size());
            for (const auto &frame:protected_frames) lsda_limits.push_back(frame.lsda);
            for (const auto &section:sections) if (section.size) {
                lsda_limits.push_back(section.rva);
                if (section.size<=UINT32_MAX-section.rva) lsda_limits.push_back(section.rva+section.size);
            }
            std::sort(lsda_limits.begin(),lsda_limits.end());
            lsda_limits.erase(std::unique(lsda_limits.begin(),lsda_limits.end()),lsda_limits.end());
        }
        // Dynamic and static tables often describe the same routine. Keep
        // aliases as roots but never infer a size from the next symbol.
        std::sort(ranges.begin(),ranges.end());
        std::size_t count=0;
        for (std::size_t i=0;i<ranges.size();) {
            const auto start=ranges[i].first;
            starts.push_back(start);
            std::uint32_t end=0;
            bool conflict=false;
            do {
                const auto candidate=ranges[i++].second;
                if (end && candidate && candidate!=end) conflict=true;
                if (candidate) end=candidate;
            } while (i<ranges.size() && ranges[i].first==start);
            if (conflict || (i<ranges.size() && ranges[i].first<end) ||
                (end && image.at(start,true).size()<end-start)) end=0;
            ranges[count++]={start,end};
        }
        ranges.resize(count);

        std::sort(names.begin(),names.end());
        names.erase(std::unique(names.begin(),names.end()),names.end());
        // A spelling at two distinct addresses cannot safely be pasted back
        // into a query. Neither address should advertise that spelling.
        for (std::size_t i=0;i<names.size();++i) {
            if ((i && names[i-1].first==names[i].first) ||
                (i+1<names.size() && names[i+1].first==names[i].first)) {
                // Such a spelling still counts as an extra alias when
                // checking whether a pair is the entire set at this RVA.
                ambiguous_names.push_back(names[i].second);
                continue;
            }
            by_address.push_back(static_cast<std::uint32_t>(i));
        }
        std::sort(ambiguous_names.begin(),ambiguous_names.end());
        std::sort(by_address.begin(),by_address.end(),[&](auto a,auto b){return names[a].second<names[b].second;});
    });
    return *this;
}

std::optional<std::pair<std::uint32_t,std::uint32_t>> NativeSymbols::function(std::uint32_t rva) const {
    const auto it=std::upper_bound(starts.begin(),starts.end(),rva);
    if (it==starts.begin()) return {};
    const auto range=ranges[it-starts.begin()-1];
    if (rva>=range.second) return {};
    return range;
}

std::optional<std::uint32_t> NativeSymbols::resolve(std::string_view name) const {
    if (name.empty()) return {};
    const auto lookup=[&](std::string_view key) {
        return std::lower_bound(names.begin(),names.end(),key,[](const auto &row,auto s){return row.first<s;});
    };
    auto it=lookup(name);
    std::string prefixed;
    if (format==Format::MachO && (it==names.end() || it->first!=name)) {
        prefixed="_"+std::string(name);
        name=prefixed;
        it=lookup(name);
    }
    if (it==names.end() || it->first!=name || (it+1!=names.end() && (it+1)->first==name)) return {};
    return it->second;
}

std::string_view NativeSymbols::label(std::uint32_t rva) const {
    const auto it=std::lower_bound(by_address.begin(),by_address.end(),rva,
                                  [&](auto i,auto address){return names[i].second<address;});
    if (it==by_address.end() || names[*it].second!=rva ||
        (it+1!=by_address.end() && names[*(it+1)].second==rva)) return {};
    return names[*it].first;
}

std::optional<std::string_view> NativeSymbols::evidence_name(std::uint32_t rva) const {
    const auto it=std::lower_bound(by_address.begin(),by_address.end(),rva,
                                  [&](auto i,auto address){return names[i].second<address;});
    if (std::binary_search(ambiguous_names.begin(),ambiguous_names.end(),rva)) return {};
    if (it==by_address.end() || names[*it].second!=rva) return std::string_view{};
    if (it+1!=by_address.end() && names[*(it+1)].second==rva) return {};
    return names[*it].first;
}

std::optional<std::uint32_t> NativeSymbols::next_named_address(std::uint32_t rva) const {
    const auto named=std::upper_bound(by_address.begin(),by_address.end(),rva,
                                      [&](auto address,auto i){return address<names[i].second;});
    const auto ambiguous=std::upper_bound(ambiguous_names.begin(),ambiguous_names.end(),rva);
    if (named==by_address.end()) {
        if (ambiguous!=ambiguous_names.end()) return *ambiguous;
        return {};
    }
    const auto address=names[*named].second;
    return ambiguous==ambiguous_names.end() ? address : std::min(address,*ambiguous);
}

std::pair<std::string_view,std::string_view> NativeSymbols::alias_pair(std::uint32_t rva) const {
    const auto it=std::lower_bound(by_address.begin(),by_address.end(),rva,
                                  [&](auto i,auto address){return names[i].second<address;});
    if (by_address.end()-it<2 || names[*it].second!=rva || names[it[1]].second!=rva ||
        (it+2!=by_address.end() && names[it[2]].second==rva) ||
        std::binary_search(ambiguous_names.begin(),ambiguous_names.end(),rva)) return {};
    return {names[*it].first,names[it[1]].first};
}

void NativeSymbols::load_slots(const Image &image) {
    std::call_once(slot_once,[&] {
        // ELF relocation tables can dwarf the names and unwind index.
        // Other formats populate their slots alongside ordinary symbols.
        if (slot_reader) slot_reader(image,*this);
        else load(image);
        std::sort(slots.begin(),slots.end());
        slots.erase(std::unique(slots.begin(),slots.end()),slots.end());
    });
}

std::string_view NativeSymbols::slot_name(const Image &image,std::uint32_t rva) {
    load_slots(image);
    const auto it=std::lower_bound(slots.begin(),slots.end(),rva,[](const auto &row,auto address){return row.first<address;});
    if (it==slots.end() || it->first!=rva || (it+1!=slots.end() && (it+1)->first==rva)) return {};
    return it->second;
}

std::optional<std::uint32_t> NativeSymbols::slot(const Image &image,std::string_view name) {
    if (name.empty()) return {};
    load_slots(image);
    if (slots.empty()) return {};
    std::call_once(slot_names_once,[&] {
        slots_by_name.resize(slots.size());
        std::iota(slots_by_name.begin(),slots_by_name.end(),0u);
        std::sort(slots_by_name.begin(),slots_by_name.end(),[&](auto a,auto b){return slots[a].second<slots[b].second;});
    });
    const auto it=std::lower_bound(slots_by_name.begin(),slots_by_name.end(),name,
                                   [&](auto i,auto key){return slots[i].second<key;});
    if (it==slots_by_name.end() || slots[*it].second!=name ||
        (it+1!=slots_by_name.end() && slots[*(it+1)].second==name)) return {};
    const auto rva=slots[*it].first;
    return slot_name(image,rva)==name ? std::optional{rva} : std::nullopt;
}
} // namespace dfa::native
