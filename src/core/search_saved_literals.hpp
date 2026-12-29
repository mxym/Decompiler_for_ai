#pragma once
#include "search_literals.hpp"
#include "miniz.h"

namespace dfa::search_detail {

// An optional section inside the existing block index. Fold complete
// compact tables into 8 MiB groups. One missing or pending source block
// makes its whole group unknown, preserving every possible match.
class SavedLiterals {
    static constexpr auto group=8u<<20;
    static constexpr std::size_t max_bytes=8u<<20;
    static constexpr std::size_t minimum=ParallelSearch::window_size;
    using Bytes=std::span<const std::uint8_t>;
public:
    struct Row {
        std::array<std::uint64_t,128> bits{};
        void unknown() { bits.fill(UINT64_MAX); }
        void add(std::span<const std::uint64_t> input) {
            if (input.size()<bits.size() || input.size()%bits.size()) return unknown();
            for (std::size_t i=0;i<input.size();i+=bits.size())
                for (std::size_t j=0;j<bits.size();++j) bits[j]|=input[i+j];
        }
        void difference(const Row &previous) {
            for (std::size_t i=0;i<bits.size();++i) bits[i]^=previous.bits[i];
        }
        void build(Bytes input) noexcept {
#if defined(DFA_SEARCH_TARGET_AVX2)
            if (has_search_avx2() && LiteralIndex::Block::dense_text(input)) {
                LiteralBits table;
                avx2_compact_bits(input,table);
                bits.fill(0);
                add(table.bits);
                return;
            }
#else
            (void)input;
#endif
            unknown();
        }
        bool possible(std::span<const LiteralQuery> keys) const {
            return keys.empty() || std::ranges::any_of(keys,[&](const auto &key) {
                return key.byte_pairs() || key.possible([&](unsigned h) {
                    return bits[(h>>6)%bits.size()]&(UINT64_C(1)<<(h&63));
                });
            });
        }
    };
    static_assert(sizeof(Row)==1024 && group%LiteralIndex::step==0);
    static constexpr std::size_t header_size=16;
    static constexpr std::string_view magic="ARSLIT02";
private:
    std::vector<Row> rows;
    std::size_t assembled=0;
    bool selective() const {
        std::size_t useful=0;
        for (const auto &row:rows) {
            unsigned count=0;
            for (auto bits:row.bits) count+=std::popcount(bits);
            useful+=count<7*sizeof(Row);
        }
        return useful && 8*useful>=rows.size();
    }
public:
    static std::size_t storage(std::size_t length) {
        if (std::endian::native!=std::endian::little || length<minimum) return 0;
        const auto count=1+(length-1)/group;
        return count<=max_bytes/sizeof(Row) ? count*sizeof(Row) : 0;
    }
    std::size_t bytes() const {return rows.capacity()*sizeof(Row);}
    bool begin(std::size_t length) {
        const auto size=storage(length);
        if (!size || !rows.empty()) return false;
        try {rows.resize(size/sizeof(Row));}
        catch (const std::bad_alloc &) {return false;}
        return true;
    }
    // Only the ordered reader can advance this cursor. A skipped,
    // truncated or repeated leaf invalidates the optional section.
    void append(const Row &row,std::size_t offset,std::size_t length,std::size_t total) {
        if (offset!=assembled || offset>=total || offset/group>=rows.size() ||
            length!=std::min<std::size_t>(2*LiteralIndex::step,total-offset)) {
            assembled=SIZE_MAX;
            return;
        }
        rows[offset/group].add(row.bits);
        assembled+=length;
    }
    bool complete(std::size_t length) const {return assembled==length && selective();}
    bool collect(const LiteralIndex &source,std::size_t length) {
        const auto size=storage(length);
        if (!size || size>source.remaining()/2 || !source.bytes()) return false;
        rows.resize(size/sizeof(Row));
        constexpr auto per_row=group/LiteralIndex::step;
        const auto count=1+(length-1)/LiteralIndex::step;
        for (std::size_t i=0;i<rows.size();++i) {
            const auto last=std::min(count,(i+1)*per_row);
            for (auto j=i*per_row;j<last;++j) {
                const auto *block=source.compact_block(j);
                if (!block) {rows[i].unknown();break;}
                rows[i].add({block->data.get(),block->words});
            }
        }
        return selective();
    }
    std::vector<std::uint8_t> encode() && {
        if (rows.empty()) return {};
        // Consecutive groups in a log often differ in just a few terms.
        // Delta coding retains every bit and makes those runs compressible.
        for (auto i=rows.size()-1;i;--i) rows[i].difference(rows[i-1]);
        const auto *data=reinterpret_cast<const std::uint8_t *>(rows.data());
        const auto size=static_cast<mz_ulong>(rows.size()*sizeof(Row));
        std::vector<std::uint8_t> packed(size);
        auto n=size;
        if (mz_compress2(packed.data(),&n,data,size,1)==MZ_OK && n<size) packed.resize(n);
        else std::memcpy(packed.data(),data,size);
        return packed;
    }
    bool decode(Bytes packed,std::size_t length,std::size_t room) {
        const auto size=storage(length);
        if (packed.empty() || packed.size()>size) return false;
        if (size>room) return true; // Keep the authenticated base index alone.
        rows.resize(size/sizeof(Row));
        auto *data=reinterpret_cast<std::uint8_t *>(rows.data());
        if (packed.size()==size) {
            std::memcpy(data,packed.data(),size);
        } else {
            mz_ulong out=static_cast<mz_ulong>(size),in=static_cast<mz_ulong>(packed.size());
            if (mz_uncompress2(data,&out,packed.data(),&in)!=MZ_OK || out!=size || in!=packed.size()) return false;
        }
        for (std::size_t i=1;i<rows.size();++i) rows[i].difference(rows[i-1]);
        return true;
    }
    static std::uint32_t checksum(Bytes payload,std::uint32_t base_checksum,Bytes stamp) {
        // Bind this optional section to both the underlying block payload
        // and the source version. A full content check still guards reuse.
        auto crc=mz_crc32(0,reinterpret_cast<const unsigned char *>(&base_checksum),sizeof(base_checksum));
        if (!stamp.empty()) crc=mz_crc32(crc,stamp.data(),stamp.size());
        return static_cast<std::uint32_t>(mz_crc32(crc,payload.data(),payload.size()));
    }
    bool excludes(std::span<const LiteralQuery> keys) const {
        return !keys.empty() && std::ranges::any_of(rows,[&](const auto &row){return !row.possible(keys);});
    }
    struct Selection {
        std::vector<std::uint8_t> keep;
        template<class Include>
        void filter(std::size_t first,std::size_t last,Include include) const {
            if (keep.empty()) return include(first,last);
            for (auto at=first;at<last;) {
                const auto end=at+std::min<std::size_t>(last-at,group-at%group);
                if (keep[at/group]) include(at,end);
                at=end;
            }
        }
    };
    Selection select(std::span<const LiteralQuery> keys) const {
        Selection result;
        if (!keys.empty()) {
            result.keep.reserve(rows.size());
            for (const auto &row:rows) result.keep.push_back(row.possible(keys));
        }
        return result;
    }
};
} // namespace dfa::search_detail
