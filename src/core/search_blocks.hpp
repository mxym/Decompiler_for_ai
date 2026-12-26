#pragma once
#include "native_cache.hpp"
#include "search_pattern.hpp"
#include "search_parallel.hpp"
#include "search_literals.hpp"
#include "dfa/mapped_file.hpp"
#include "miniz.h"
#include <algorithm>
#include <array>
#include <bitset>
#include <cstring>
#include <memory>
#include <optional>
#include <string>

namespace dfa::search_detail {
// Two necessary conditions: a folded byte must occur and each successive
// high-nibble pair must occur. Exact matching still decides every reported hit.
struct BlockMask {
    std::array<std::uint64_t,8> bits{};
    // Four-byte fingerprints can rule out a long literal even when every
    // byte of that literal occurs separately. Unknown grams admit all words.
    std::array<std::uint64_t,4> grams{};
    bool operator==(const BlockMask &) const = default;
    void mark(unsigned part, unsigned key) { bits[part + key/64] |= UINT64_C(1) << (key%64); }
    bool includes(const BlockMask &word) const {
        for (std::size_t i=0; i<bits.size(); ++i)
            if (word.bits[i] & ~bits[i]) return false;
        for (std::size_t i=0; i<grams.size(); ++i)
            if (word.grams[i] & ~grams[i]) return false;
        return true;
    }
    bool includes_any(std::span<const BlockMask> words) const {
        return std::any_of(words.begin(), words.end(), [&](const auto &word) { return includes(word); });
    }
};
static_assert(sizeof(BlockMask)==96);
inline unsigned folded(unsigned b) { return b>='A' && b<='Z' ? b+32 : b; }
inline const BlockMask &full_block_mask() {
    static const BlockMask all = [] {
        BlockMask mask;
        for (unsigned i=0;i<256;++i) { mask.mark(0,folded(i)); mask.mark(4,i); }
        return mask;
    }();
    return all;
}
inline BlockMask block_mask(std::span<const std::uint8_t> data) {
    const auto &all=full_block_mask();
    BlockMask mask;
    if (data.empty()) return mask;
    unsigned previous = folded(data.front());
    mask.mark(0,previous);
    std::size_t pos=1;
    while (pos<data.size()) {
        const auto end=pos+std::min<std::size_t>(4096,data.size()-pos);
        while(pos<end) {
            const auto raw=data[pos++];
            const auto b=folded(raw);
            mask.mark(0,b);
            mask.mark(4,(previous & 0xf0) | (b>>4));
            previous=b;
            if(end-pos>=64 && data[pos]==raw && data[pos+1]==raw) {
                const auto repeated=UINT64_C(0x0101010101010101)*raw;
                while(end-pos>=64) {
                    std::uint64_t diff=0;
                    for(unsigned j=0;j<8;++j) {
                        std::uint64_t value;
                        std::memcpy(&value,data.data()+pos+8*j,8);
                        diff |= value ^ repeated;
                    }
                    if(diff) break;
                    mask.mark(4,(b & 0xf0) | (b>>4));
                    pos+=64;
                }
            }
        }
        if(mask.bits==all.bits) break;
#if defined(DFA_SEARCH_TARGET_AVX2)
        if(data.size()-pos>=4096 && has_search_avx2()) {
            avx2_complete_mask(data.data(),pos,data.size(),mask.bits,all.bits);
            break;
        }
#endif
    }
    return mask;
}

inline void mark_grams(BlockMask &mask, std::span<const std::uint8_t> data) {
    std::uint32_t gram=0;
    for (std::size_t i=0; i<data.size(); ++i) {
        gram=(gram<<8) | folded(data[i]);
        if (i>=3) {
            const auto slot=((gram ^ (gram>>16))*UINT32_C(0x9e3779b1)) >> 24;
            mask.grams[slot/64] |= UINT64_C(1) << (slot%64);
        }
    }
}

inline BlockMask word_mask(std::span<const std::uint8_t> data) {
    auto mask=block_mask(data);
    mark_grams(mask,data);
    return mask;
}

// Inspect a small prefix for a repeating record, then prove periodicity
// with one contiguous comparison. A sampled match alone is never sufficient.
inline std::size_t verified_period(std::span<const std::uint8_t> data) {
    const auto used=data.size();
    if (used>=512) {
        const auto probe=std::min<std::size_t>(4096,used/2);
        std::size_t offset=1;
        // Bound header searches even for padded rows with a frequent first
        // byte and a different identifier in every row.
        unsigned proofs=0;
        for (unsigned candidates=0; offset<=probe && candidates<128 && proofs<2; ++candidates) {
            const auto *candidate=static_cast<const std::uint8_t *>(
                std::memchr(data.data()+offset,data[0],probe-offset+1));
            if (!candidate) break;
            const auto period=static_cast<std::size_t>(candidate-data.data());
            offset=period+1;
            const auto length=used-period;
            // Neighboring rows can share their header. Sample distant fields
            // before spending a whole-block comparison on a potential period.
            if (std::memcmp(candidate,data.data(),32) ||
                std::memcmp(candidate+length/2,data.data()+length/2,32) ||
                std::memcmp(candidate+length-32,data.data()+length-32,32))
                continue;
            ++proofs;
            if (!std::memcmp(candidate+32,data.data()+32,length-32)) return period;
        }
    }
    return 0;
}

inline BlockMask file_block_mask(std::span<const std::uint8_t> data, std::size_t used) {
    if (const auto period=verified_period(data.first(used))) {
        // Include the transition to the next block, whose contents may
        // have a completely different alphabet.
        auto mask=word_mask(data.first(period+3));
        const auto edge=word_mask(data.subspan(used-3));
        for (std::size_t j=0;j<mask.bits.size();++j) mask.bits[j]|=edge.bits[j];
        for (std::size_t j=0;j<mask.grams.size();++j) mask.grams[j]|=edge.grams[j];
        return mask;
    }
    auto mask=block_mask(data);
    mask.grams.fill(UINT64_MAX);
    return mask;
}

struct MaskRun {
    BlockMask mask;
    std::uint32_t end; // Exclusive block ordinal.
};

struct BlockSelection {
    MappedFile::Ranges ranges; // Candidate starts relative to the selected view.
    std::size_t bytes = 0;
};

class BlockIndex {
  public:
    static constexpr std::size_t prefix = 64, min_block = 256u << 10;
    static constexpr std::size_t min_file = 8u << 20;
    std::size_t step = min_block, count;

    BlockIndex(const std::filesystem::path &file, std::size_t length, std::optional<std::uint32_t> member,
               std::uint32_t crc, const MappedFile *source = nullptr) : size_(length) {
        auto purpose = std::string("search-blocks-v1");
        if (member) purpose += ":zip:" + std::to_string(*member) + ":" + std::to_string(crc);
        key_ = native::cache_path(file, length, purpose, native::CacheStamp::FileIdentity, source);
        while ((length - 1) / step >= (16u << 20) / legacy_size)
            step *= 2;
        count = 1 + (length - 1) / step;
    }

    bool cacheable() const { return !key_.empty(); }
    bool loaded() const { return !runs.empty(); }
    bool has_blocks() const { return loaded() || captured_count!=0; }
    std::size_t literal_bytes() const { return literals.bytes(); }

    bool prepare_literals(std::size_t first,std::size_t last,std::size_t budget,LiteralKind kind) {
        literals.collect();
        return last<=size_ && !literals.complete(size_,kind) && literals.admit(first,last,budget);
    }
    enum class Capture { Local, Mapped, Streamed };
    void observe_again(std::span<const std::uint8_t> bytes,std::size_t origin,std::size_t first,
                       std::size_t end,ParallelSearch *workers,Capture access,LiteralKind kind) {
        // A streamed window is about to be reused. Learn directly from
        // the bytes already in memory, without rereading them next time.
        literals.observe(bytes,origin,first,end,size_,[&](auto pos) {
            return access==Capture::Streamed || loaded() || known(pos/step);
        },workers,access==Capture::Mapped,kind);
    }

    static BlockMask query_mask(const Pattern &pattern) {
        const auto keys = pattern.keys();
        return word_mask(keys.first(std::min(keys.size(), prefix)));
    }

    // The saved mask includes the following prefix - 1 bytes. It filters
    // candidate starts, so an exact match may extend beyond a selected run.
    std::optional<BlockSelection> select(std::span<const BlockMask> words, std::size_t begin, std::size_t end,
                                         const LiteralQuery &literal={}) const {
        if (!has_blocks() || end > size_ || begin > end)
            return {};
        BlockSelection selection;
        const auto length = end - begin;
        auto include=[&](std::size_t first,std::size_t last) {
            selection.bytes += last - first;
            if (!selection.ranges.empty() && selection.ranges.back().second == first - begin)
                selection.ranges.back().second = last - begin;
            else
                selection.ranges.emplace_back(first - begin, last - begin);
        };
        auto visit=[&](std::size_t first,std::size_t last,const BlockMask *mask) {
            if (!mask || mask->includes_any(words)) literals.select(literal,first,last,include);
        };
        if (loaded()) {
            auto run=std::upper_bound(runs.begin(),runs.end(),begin/step,
                                      [](std::size_t block,const MaskRun &r){return block<r.end;});
            for (auto first=begin;first<end;++run) {
                const auto last=std::min(end,block_end(run->end-1));
                visit(first,last,&run->mask);
                first=last;
            }
        } else for (auto first=begin;first<end;) {
            const auto id=first/step;
            const auto &page=captured[id/page_blocks];
            const auto last_block=page ? id : std::min(count,(id/page_blocks+1)*page_blocks)-1;
            const auto last=std::min(end,block_end(last_block));
            visit(first,last,page && page->known[id%page_blocks] ? &page->masks[id%page_blocks] : nullptr);
            first=last;
        }
        if (length && selection.bytes==length) return {};
        if (selection.bytes>length-length/4 && !selection.ranges.empty()) {
            // A dense selection can still have a long rejected prefix, a late
            // suffix, or a resource gap. Read across short interior gaps in
            // the same disk window while retaining the large exclusions.
            std::size_t keep=1;
            for (std::size_t i=1;i<selection.ranges.size();++i) {
                const auto [lo,hi]=selection.ranges[i];
                auto &last=selection.ranges[keep-1];
                if (lo-last.second<(4u<<20)) {
                    selection.bytes+=lo-last.second;
                    last.second=hi;
                } else selection.ranges[keep++]={lo,hi};
            }
            selection.ranges.resize(keep);
            if (selection.bytes==length) return {};
        }
        return selection;
    }

    void append(const BlockMask &mask, std::uint32_t end) {
        if (!runs.empty() && runs.back().mask == mask)
            runs.back().end = end;
        else
            runs.push_back({mask, end});
    }

    // The supplied window belongs to the selected artifact and is already
    // available to the search. Only complete file-aligned blocks and their
    // trailing prefix can exclude future matches. Holes stay eligible.
    void observe(std::span<const std::uint8_t> bytes,std::size_t origin,std::size_t first,std::size_t end,
                 ParallelSearch *workers=nullptr) {
        if (loaded() || first>=end || end>bytes.size() ||
            origin>size_ || bytes.size()>size_-origin) return;
        const auto visible=origin+bytes.size(), finish=origin+end;
        auto pos=origin+first;
        if (workers) {
            const auto after=visible==size_ ? finish : std::min(finish,visible-std::min(visible,prefix-1));
            const auto last=after==size_ ? count : after/step;
            const auto head=pos/step+(pos%step!=0);
            if (last>head+1) {
                std::vector<std::size_t> ids;
                for (auto id=head;id<last;++id) if (!known(id)) ids.push_back(id);
                if (!ids.empty()) {
                    std::vector<BlockMask> masks(ids.size());
                    workers->each_index(ids.size(),[&](std::size_t i) noexcept {
                        const auto begin=ids[i]*step, stop=block_end(ids[i]), used=stop-begin;
                        masks[i]=file_block_mask(bytes.subspan(begin-origin,used+std::min(prefix-1,size_-stop)),used);
                    });
                    for (std::size_t i=0;i<ids.size();++i) remember(ids[i],masks[i]);
                }
            }
        }
        const auto begin=pos/step*step;
        if (pending_end!=SIZE_MAX && pending_end/step==pos/step && pos<=pending_end)
            pos=pending_end;
        else if (begin>=origin && pos-begin<=min_block)
            pos=begin;
        while (pos<finish) {
            const auto id=pos/step, stop=block_end(id);
            if (known(id)) { pos=stop; continue; }
            if (pos%step==0) { pending_mask={}; pending_end=pos; }
            else if (pending_end!=pos) { pos=stop; continue; }
            auto next=pos+std::min({min_block,finish-pos,stop-pos});
            if (visible!=size_ && visible-next<prefix-1) {
                if (visible-pos<=prefix-1) break;
                next=visible-(prefix-1);
            }
            const auto ahead=std::min(prefix-1,size_-next);
            const auto mask=file_block_mask(bytes.subspan(pos-origin,next-pos+ahead),next-pos);
            for (std::size_t i=0;i<mask.bits.size();++i) pending_mask.bits[i]|=mask.bits[i];
            for (std::size_t i=0;i<mask.grams.size();++i) pending_mask.grams[i]|=mask.grams[i];
            pos=next;
            pending_end=pos;
            if (pos!=stop) continue;
            remember(id,pending_mask);
            pending_end=SIZE_MAX;
        }
        if (captured_count==count) {
            for (std::size_t id=0;id<count;++id)
                append(captured[id/page_blocks]->masks[id%page_blocks],static_cast<std::uint32_t>(id+1));
            clear_capture();
            save();
        }
    }

    bool load() {
        if (loaded()) return true;
        if (key_.empty()) return false;
        MappedFile saved(key_);
        const auto bytes = saved.bytes();
        if (!saved.valid() || bytes.size() < 12) return false;
        const auto check = read32(bytes.data() + 8);
        if (!std::memcmp(bytes.data(), "ARSBLK01", 8)) {
            const auto raw = bytes.subspan(12);
            if (raw.size() != count * legacy_size || checksum(raw) != check) return false;
            for (std::size_t i = 0; i < count; ++i) {
                BlockMask mask;
                std::memcpy(mask.bits.data(), raw.data() + i * legacy_size, legacy_size);
                mask.grams.fill(UINT64_MAX);
                append(mask, static_cast<std::uint32_t>(i + 1));
            }
            clear_capture();
            return true;
        }
        if (bytes.size() < 16 || std::memcmp(bytes.data(), "ARS4R", 5)) return false;
        const bool packed = !std::memcmp(bytes.data()+5, "Z01", 3);
        if (!packed && std::memcmp(bytes.data()+5, "L01", 3)) return false;
        const auto rows = read32(bytes.data()+12);
        if (!rows || rows > count) return false;
        const auto length = std::size_t(rows) * row_size;
        auto payload = bytes.subspan(16);
        std::vector<std::uint8_t> unpacked;
        if (packed) {
            if (payload.empty() || payload.size() >= length) return false;
            unpacked.resize(length);
            mz_ulong out = static_cast<mz_ulong>(length), in = static_cast<mz_ulong>(payload.size());
            if (mz_uncompress2(unpacked.data(), &out, payload.data(), &in) != MZ_OK ||
                out != length || in != payload.size()) return false;
            payload = unpacked;
        }
        if (payload.size() != length || checksum(payload) != check) return false;
        std::vector<MaskRun> valid(rows);
        std::uint32_t prior = 0;
        for (auto &run : valid) {
            run.end = read32(payload.data());
            if (run.end <= prior || run.end > count) return false;
            prior = run.end;
            std::memcpy(&run.mask, payload.data()+4, sizeof(run.mask));
            payload = payload.subspan(row_size);
        }
        if (prior != count) return false;
        runs.swap(valid);
        clear_capture();
        return true;
    }

    void save() const {
        if (key_.empty() || runs.empty() || runs.back().end != count) return;
        std::size_t selective = 0, begin = 0;
        for (const auto &run : runs) {
            const auto end = run.end == count ? size_ : std::size_t(run.end)*step;
            if (run.mask.bits != full_block_mask().bits ||
                std::any_of(run.mask.grams.begin(),run.mask.grams.end(),[](auto n){return n!=UINT64_MAX;}))
                selective += end-begin;
            begin = end;
        }
        if (selective < size_/16) return;

        const auto raw_size=count*legacy_size;
        std::vector<std::uint8_t> data(runs.size()*row_size);
        auto *out=data.data();
        for (const auto &run : runs) {
            std::memcpy(out, &run.end, 4);
            std::memcpy(out+4, &run.mask, sizeof(run.mask));
            out += row_size;
        }
        auto check=checksum(data);
        const char *tag="ARS4RL01";
        // A large uniform file often needs just one or two runs. Those masks
        // also compress well. The output buffer enforces the minimum saving.
        {
            std::vector<std::uint8_t> packed(std::min(raw_size-4, data.size()-data.size()/8));
            mz_ulong used=static_cast<mz_ulong>(packed.size());
            if (mz_compress2(packed.data(),&used,data.data(),static_cast<mz_ulong>(data.size()),1)==MZ_OK) {
                packed.resize(used);
                packed.swap(data);
                tag="ARS4RZ01";
            }
        }
        const bool grouped=data.size()+4<=raw_size;
        if (!grouped) {
            // Keep the original disk budget even for uncompressible indexes.
            data.resize(raw_size);
            out=data.data();
            std::uint32_t begin_block=0;
            for (const auto &run : runs) {
                for (;begin_block<run.end;++begin_block,out+=legacy_size)
                    std::memcpy(out,run.mask.bits.data(),legacy_size);
            }
            check=checksum(data);
            tag="ARSBLK01";
        }
        native::save_cache_stream(key_, 16 + (16u<<20), [&](std::ostream &file) {
            file.write(tag, 8);
            file.write(reinterpret_cast<const char *>(&check), 4);
            if (grouped) {
                const auto n = static_cast<std::uint32_t>(runs.size());
                file.write(reinterpret_cast<const char *>(&n), 4);
            }
            file.write(reinterpret_cast<const char *>(data.data()), static_cast<std::streamsize>(data.size()));
            return bool(file);
        });
    }

  private:
    static constexpr std::size_t legacy_size = sizeof(BlockMask::bits);
    static constexpr std::size_t row_size = 4 + sizeof(BlockMask);
    std::size_t size_;
    std::filesystem::path key_;
    std::vector<MaskRun> runs;
    LiteralIndex literals;
    static constexpr std::size_t page_blocks=256;
    struct CapturePage {
        std::bitset<page_blocks> known;
        std::array<BlockMask,page_blocks> masks;
    };
    std::vector<std::unique_ptr<CapturePage>> captured;
    std::size_t captured_count=0, pending_end=SIZE_MAX;
    BlockMask pending_mask;
    std::size_t block_end(std::size_t id) const { return id+1==count ? size_ : (id+1)*step; }
    bool known(std::size_t id) const {
        return !captured.empty() && captured[id/page_blocks] && captured[id/page_blocks]->known[id%page_blocks];
    }
    void remember(std::size_t id,const BlockMask &mask) {
        if (captured.empty()) captured.resize(1+(count-1)/page_blocks);
        auto &page=captured[id/page_blocks];
        if (!page) page=std::make_unique<CapturePage>();
        page->known.set(id%page_blocks);
        page->masks[id%page_blocks]=mask;
        ++captured_count;
    }
    void clear_capture() { captured.clear(); captured_count=0; pending_end=SIZE_MAX; }
    static std::uint32_t read32(const std::uint8_t *p) {
        std::uint32_t value;
        std::memcpy(&value, p, 4);
        return value;
    }
    static std::uint32_t checksum(std::span<const std::uint8_t> bytes) {
        return static_cast<std::uint32_t>(mz_crc32(0, bytes.data(), bytes.size()));
    }
};
} // namespace dfa::search_detail
