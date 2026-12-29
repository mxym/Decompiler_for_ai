#include "native_xref_archive.hpp"
#include "native_xref_index.hpp"
#include "native_xref_request.hpp"
#include "dfa/mapped_file.hpp"
#include "dfa/sha256.hpp"
#include <algorithm>
#include <bitset>
#include <cstring>

namespace dfa::native::xref {
namespace {
using Record=RegionArchives::Member;
using Raw=std::span<const std::uint8_t>;
constexpr auto width=RegionArchives::band_size;
constexpr auto limit=RegionArchives::file_limit;
constexpr std::string_view marker="DFAXPK01";
constexpr unsigned header=8+64;
constexpr unsigned entry=8;

std::uint32_t word(const std::uint8_t *p) {
    std::uint32_t n;
    std::memcpy(&n,p,sizeof(n));
    return n;
}

// Every member is the original DFAXREG1 record, including its ID and
// checksum. Lengths only locate candidates. Readers verify the selected
// member independently before exposing anything to the query engine.
template<class Visit>
bool parse(Raw bytes,std::string_view owner,unsigned band,Visit visit) {
    if (owner.size()!=64 || bytes.size()<=header || bytes.size()>limit ||
        std::memcmp(bytes.data(),marker.data(),marker.size()) ||
        std::memcmp(bytes.data()+marker.size(),owner.data(),owner.size())) return false;
    std::bitset<width> used;
    for (std::size_t at=header;at<bytes.size();) {
        if (bytes.size()-at<entry) return false;
        const auto id=word(bytes.data()+at),length=word(bytes.data()+at+4);
        at+=entry;
        if (id/width!=band || used.test(id%width) || length<64 || length>bytes.size()-at) return false;
        used.set(id%width);
        visit(id,bytes.subspan(at,length));
        at+=length;
    }
    return true;
}

// save_cache_stream takes the cache writer lock before invoking us.
// Import the previous generation here, never before waiting for the
// lock. New members replace their old versions. Evict the oldest
// remaining records first, accounting for all framing bytes.
bool merge(std::ostream &out,const std::filesystem::path &file,std::string_view owner,
           std::span<const Record> added) {
    if (owner.size()!=64 || added.empty()) return false;
    const auto band=added.front().id/width;
    std::bitset<width> replace;
    std::size_t bytes=header;
    for (auto [id,item]:added) {
        if (id/width!=band || replace.test(id%width) || item->limit>limit-entry ||
            bytes>limit-entry-item->limit) return false;
        replace.set(id%width);
        bytes+=entry+item->limit;
    }
    MappedFile old(file);
    std::vector<Raw> keep;
    if (old.valid() && !parse(old.bytes(),owner,band,[&](std::uint32_t id,Raw record) {
        if (replace.test(id%width)) return;
        keep.push_back(record);
        bytes+=entry+record.size();
    })) keep.clear();
    out.write(marker.data(),marker.size());
    out.write(owner.data(),owner.size());
    for (auto previous:keep) {
        if (bytes>limit) { bytes-=entry+previous.size(); continue; }
        // Include its exact length and ID. A damaged member cannot
        // authorize the query of another region in the same band.
        out.write(reinterpret_cast<const char *>(previous.data()-entry),
                  static_cast<std::streamsize>(entry+previous.size()));
    }
    for (auto [id,item]:added) {
        if (Request::stopped()) return false;
        const std::uint32_t fields[]{id,static_cast<std::uint32_t>(item->limit)};
        out.write(reinterpret_cast<const char *>(fields),sizeof(fields));
        const auto start=out.tellp();
        if (start<0 || !item->write(out) || out.tellp()-start!=static_cast<std::streamoff>(item->limit)) return false;
    }
    return bool(out);
}
} // namespace

std::filesystem::path RegionArchives::path(const std::filesystem::path &directory,std::uint32_t band) {
    const auto key=directory.stem().string()+":xref-pack-v1:"+std::to_string(band);
    return directory.parent_path()/(sha256_bytes({reinterpret_cast<const std::uint8_t *>(key.data()),key.size()})+".qix");
}

bool RegionArchives::contains(const std::filesystem::path &directory,std::uint32_t id) {
    const auto band=id/width;
    MappedFile file(path(directory,band));
    Raw member;
    return file.valid() && parse(file.bytes(),directory.stem().string(),band,[&](auto i,Raw view) {
        if (i==id) member=view;
    }) && !EncodedIndex::checked_region(member,id).empty();
}

RegionArchives::Bytes RegionArchives::read(const std::filesystem::path &directory,std::uint32_t id) {
    const auto band=id/width;
    if (band>=bands_.size()) return {};
    auto &book=bands_[band];
    if (!book) {
        // Do not pin a mapped archive across queries. In particular,
        // open mappings can block replacement on exFAT.
        auto next=std::make_unique<Band>();
        MappedFile old(path(directory,band));
        if (old.valid()) {
            const auto raw=old.bytes();
            if (parse(raw,directory.stem().string(),band,[&](auto i,Raw v) {
                next->records[i%width]={static_cast<unsigned>(v.data()-raw.data()),static_cast<unsigned>(v.size())};
            })) next->bytes.assign(raw.begin(),raw.end());
        }
        const auto charge=sizeof(Band)+next->bytes.capacity();
        if (charge>capacity) return {};
        while (retained_>capacity-charge) {
            auto victim=bands_.end();
            for (auto it=bands_.begin();it!=bands_.end();++it)
                if (*it && (victim==bands_.end() || (*it)->used<(*victim)->used)) victim=it;
            if (victim==bands_.end()) return {};
            retained_-=sizeof(Band)+(*victim)->bytes.capacity();
            victim->reset();
        }
        retained_+=charge;
        book=std::move(next);
    }
    book->used=++clock_;
    const auto [off,size]=book->records[id%width];
    if (!size || book->bytes.empty()) return {};
    return {book->bytes.begin()+off,book->bytes.begin()+off+size};
}

void RegionArchives::save(const std::filesystem::path &directory,std::span<Member> members) {
    std::stable_sort(members.begin(),members.end(),[](const auto &a,const auto &b) {
        return a.id/width<b.id/width;
    });
    const auto owner=directory.stem().string();
    while (!members.empty()) {
        const auto band=members.front().id/width;
        const auto file=path(directory,band);
        std::size_t bytes=header,n=0;
        for (const auto &item:members) {
            if (item.id/width!=band || item.record->limit>limit-entry ||
                bytes>limit-entry-item.record->limit) break;
            bytes+=entry+item.record->limit;
            ++n;
        }
        if (!n) { members=members.subspan(1); continue; }
        const auto group=members.first(n);
        if (save_cache_stream(file,limit,[&](std::ostream &out) { return merge(out,file,owner,group); },directory))
            for (auto &item:group) item.record->saved=true;
        members=members.subspan(n);
    }
}
} // namespace dfa::native::xref
