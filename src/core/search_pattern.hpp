#pragma once

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstring>
#include <span>
#include <string_view>
#include <utility>
#include <vector>

#include "search_avx2.hpp"

namespace dfa::search_detail {
#if defined(DFA_SEARCH_TARGET_AVX2)
// Even one candidate per vector is expensive for a multi-KiB word.
// Account for the intervals between masks before switching to Two-Way.
inline bool dense_candidates(std::size_t width,unsigned mask,std::size_t distance,std::size_t &compared) {
    if (width<32) return false;
    const auto count=std::popcount(mask);
    if (count>=4) return true;
    if (width<128) return false;
    compared+=width*count;
    return compared>4*width && (compared-4*width)/16>distance;
}
#endif

class Pattern {
  public:
    Pattern(std::string_view text,bool ignore_case,bool wide,bool project_ascii=false,bool big_endian=false)
        : ignore_case_(ignore_case) {
        auto append = [&](std::uint8_t c, bool ascii) {
            bytes_.push_back(key(c));
            exact_.push_back(ascii ? key(c) : c);
            // ORing this bit is equivalent to ASCII case folding only for a
            // letter in the query. Never fold bytes inside a non-ASCII unit.
            fold_mask_.push_back(ignore_case_ && ascii && key(c)>='a' && key(c)<='z' ? 32 : 0);
            unit_factor_|=ignore_case_ && !ascii && key(c)>='a' && key(c)<='z';
        };
        if (!wide) {
            for (unsigned char c : text)
                append(c, true);
        } else {
            for (std::size_t i = 0; i < text.size();) {
                const auto lead = static_cast<unsigned char>(text[i++]);
                std::uint32_t cp = lead;
                if (lead >= 128) {
                    unsigned more = lead < 0xe0 ? 1 : lead < 0xf0 ? 2 : 3;
                    cp = lead & (0x7f >> (more + 1));
                    if (lead < 0xc2 || lead > 0xf4 || more > text.size() - i) {
                        bytes_.clear();
                        return;
                    }
                    for (unsigned j = 0; j < more; ++j) {
                        auto c = static_cast<unsigned char>(text[i++]);
                        if ((c & 0xc0) != 0x80) {
                            bytes_.clear();
                            return;
                        }
                        cp = (cp << 6) | (c & 63);
                    }
                    if ((more == 2 && cp < 0x800) || (more == 3 && cp < 0x10000) || (cp >= 0xd800 && cp <= 0xdfff) ||
                        cp > 0x10ffff) {
                        bytes_.clear();
                        return;
                    }
                }
                auto unit = [&](std::uint32_t u) {
                    if (big_endian) append(static_cast<std::uint8_t>(u>>8),false);
                    append(static_cast<std::uint8_t>(u), u < 128);
                    if (!big_endian) append(static_cast<std::uint8_t>(u>>8),false);
                };
                if (cp < 0x10000)
                    unit(cp);
                else {
                    cp -= 0x10000;
                    unit(0xd800 + (cp >> 10));
                    unit(0xdc00 + (cp & 1023));
                }
            }
        }
        if (wide && !big_endian && project_ascii && text.size()>=2 &&
            std::all_of(text.begin(),text.end(),[](unsigned char c){return c>0 && c<128;})) {
            // ASCII wide text has the same alternating payload in either
            // byte order. Keep one pattern and verify the adjacent zero in
            // the original view before accepting a hit.
            projected_=true;
            bytes_.pop_back();
            exact_.pop_back();
            fold_mask_.pop_back();
        }
        skip_.fill(size());
        for (std::size_t i = 0; i + 1 < size(); ++i)
            skip_[bytes_[i]] = size() - 1 - i;
        // Prefer a second distinct nonzero character to UTF-16 padding.
        for (std::size_t i = size(); i > 1; --i) {
            if (bytes_[i - 1] != 0 && bytes_[i - 1] != bytes_[0]) {
                anchor_ = i - 1;
                break;
            }
        }
        if (!anchor_ && size() > 1)
            anchor_ = size() - 1;
        if (size()>=32) {
            anchor_repetition();
            factor();
        }
    }

    std::size_t size() const { return bytes_.size(); }
    bool projected() const { return projected_; }
    std::size_t width() const { return size()+projected_; }
    std::size_t anchor_offset() const { return anchor_; }
    std::size_t repeat_period() const { return period_; }
    SearchAnchors anchors() const { return {anchor_, bytes_[0], bytes_[anchor_]}; }
    bool anchor_matches(const std::uint8_t *at) const {
        return (at[anchor_] | fold_mask_[anchor_]) == exact_[anchor_];
    }
    void choose_anchor(const std::array<unsigned, 256> &counts) {
        auto best = anchor_;
        for (std::size_t i = 1; i < size(); ++i)
            if (counts[bytes_[i]] < counts[bytes_[best]])
                best = i;
        // Keep the existing anchor on nearly uniform data.
        if (size() && counts[bytes_[best]] * 4 < counts[bytes_[anchor_]])
            anchor_ = best;
    }
    std::span<const std::uint8_t> keys() const { return bytes_; }
    // Byte pairs unaffected by ASCII case folding. A byte spelling an
    // uppercase letter inside a non-ASCII UTF-16 unit is still exact.
    std::size_t fixed_pairs(std::span<std::uint16_t> out) const {
        std::size_t count=0;
        const auto end=std::min(size(),out.size()+1);
        for (std::size_t i=1;i<end;++i)
            if (!fold_mask_[i-1] && !fold_mask_[i])
                out[count++]=static_cast<std::uint16_t>(exact_[i-1] | (unsigned(exact_[i])<<8));
        return count;
    }
    void append_gpu_word(std::vector<std::uint16_t> &out) const {
        for (std::size_t i = 0; i < size(); ++i)
            out.push_back(exact_[i] | (std::uint16_t(fold_mask_[i] != 0) << 8));
    }
    bool matches(const std::uint8_t *at) const {
        if (!ignore_case_)
            return std::memcmp(at, bytes_.data(), size()) == 0;
        if (size() >= 8) {
            // Test the end first. Prefixes are already common among starts
            // selected by the anchor or a multi-pattern bucket.
            const auto equal = [&](std::size_t i) {
                std::uint64_t data, mask, expected;
                std::memcpy(&data, at+i, 8);
                std::memcpy(&mask, fold_mask_.data()+i, 8);
                std::memcpy(&expected, exact_.data()+i, 8);
                return (data | mask) == expected;
            };
            const auto tail = size()-8;
            if (!equal(tail)) return false;
            for (std::size_t i=0; i<tail; i+=8)
                if (!equal(i)) return false;
            return true;
        }
        for (std::size_t i = 0; i < size(); ++i)
            if ((at[i] | fold_mask_[i]) != exact_[i])
                return false;
        return true;
    }

    // [from, end) contains candidate starts. The caller retains the following
    // bytes in the mapped view, including when a match straddles a scan block.
    std::size_t find(std::span<const std::uint8_t> data, std::size_t from, std::size_t end) const {
        if (!size() || size() > data.size())
            return std::string_view::npos;
        end = std::min(end, data.size() - size() + 1);
        if (from >= end)
            return std::string_view::npos;
#if defined(DFA_SEARCH_TARGET_AVX2)
        if (has_search_avx2() && end-from>=32)
            return find_avx2(data.data(), from, end);
#endif
        return find_scalar(data.data(), from, end);
    }

  private:
    void anchor_repetition() {
        // A repeating header can make both end bytes pass at nearly every
        // candidate. A record can itself begin with padding, so keep
        // extending the prefix after the first broken period. The longest
        // repeated prefix describes the record better than its padding.
        std::array<std::uint16_t,1024> borders;
        const auto probe = std::min(borders.size(),size()/2);
        borders[0] = 0;
        std::size_t border = 0;
        for (std::size_t i=1; i<probe; ++i) {
            if (i>=16 && border>=i-border && bytes_[i]!=bytes_[border]) {
                anchor_=i;
                period_=i-border;
            }
            while (border && bytes_[i]!=bytes_[border]) border=borders[border-1];
            if (bytes_[i]==bytes_[border]) ++border;
            borders[i]=static_cast<std::uint16_t>(border);
        }
        const auto period=probe-border;
        if (period<=border) for (std::size_t i=probe; i<size(); ++i) {
            if (bytes_[i]!=bytes_[i-period]) {
                anchor_=i;
                period_=period;
                break;
            }
        }
        if (!period_) return;
        // Prefer a rare byte in the differing field. The preceding
        // record must still give a valid contrast for collect_breaks().
        std::array<unsigned,256> frequency{};
        for (std::size_t i=0;i<period_;++i) ++frequency[bytes_[i]];
        const auto end=anchor_+std::min<std::size_t>(32,size()-anchor_);
        for (auto i=anchor_+1;i<end;++i)
            if (bytes_[i]!=bytes_[i-period_] && frequency[bytes_[i]]<frequency[bytes_[anchor_]])
                anchor_=i;
    }

    std::uint8_t key(std::uint8_t c) const {
        return ignore_case_ && c >= 'A' && c <= 'Z' ? static_cast<std::uint8_t>(c + 32) : c;
    }

    // Critical factorization for a Two-Way search. Long repetitive inputs
    // can give Horspool a unit shift at every start. Compute the two maximal
    // suffixes once, using constant auxiliary space for each pattern.
    void factor() {
        // If a byte of a non-ASCII UTF-16 unit resembles a Latin letter,
        // byte folding represents a superset, not equality. Factor those
        // patterns over complete units in their original byte order.
        const auto count=unit_factor_ ? size()/2 : size();
        const auto value=[&](std::size_t i) {
            return unit_factor_ ? (unsigned(exact_[i*2])<<8)|exact_[i*2+1] : unsigned(bytes_[i]);
        };
        auto suffix=[&](bool reverse) {
            std::size_t left=0,right=1,matched=0,period=1;
            while (right+matched<count) {
                const auto a=value(left+matched),b=value(right+matched);
                if (a==b) {
                    if (++matched==period) {right+=period;matched=0;}
                } else if ((a>b)!=reverse) {
                    right+=matched+1;
                    matched=0;
                    period=right-left;
                } else {
                    left=right++;
                    matched=0;
                    period=1;
                }
            }
            return std::pair{left,period};
        };
        const auto forward=suffix(false),backward=suffix(true);
        const auto [split,period]=forward.first>=backward.first ? forward : backward;
        split_=split;
        bool periodic=period<=count-split;
        for (std::size_t i=0;periodic && i<split;++i) periodic=value(i)==value(i+period);
        if (periodic) {
            jump_=period;
            known_=count-period;
        } else {
            jump_=std::max(split,count-split);
            known_=0;
        }
    }

    template<unsigned Width>
    std::size_t find_aligned(const std::uint8_t *data,std::size_t pos,std::size_t end) const {
        const auto count=size()/Width;
        const auto equal=[&](std::size_t i) {
            if constexpr (Width==1) return key(data[pos+i])==bytes_[i];
            const auto off=i*2;
            return (data[pos+off]|fold_mask_[off])==exact_[off] &&
                   (data[pos+off+1]|fold_mask_[off+1])==exact_[off+1];
        };
        std::size_t known=0;
        while (pos<end) {
            auto i=std::max(split_,known);
            while (i<count && equal(i)) ++i;
            if (i<count) {
                pos+=Width*(i-split_+1);
                known=0;
                continue;
            }
            i=split_;
            while (i>known && equal(i-1)) --i;
            if (i<=known) return pos;
            pos+=Width*jump_;
            known=known_;
        }
        return std::string_view::npos;
    }

    std::size_t find_linear(const std::uint8_t *data,std::size_t pos,std::size_t end) const {
        if (!unit_factor_) return find_aligned<1>(data,pos,end);
        const auto first=find_aligned<2>(data,pos,end);
        return std::min(first,find_aligned<2>(data,pos+1,std::min(first,end)));
    }

    std::size_t find_scalar(const std::uint8_t *data, std::size_t pos, std::size_t end) const {
        const auto begin=pos;
        std::size_t probes=0,checks=0;
        while (pos < end) {
            const auto tail = key(data[pos + size() - 1]);
            if (tail==bytes_.back() && key(data[pos+anchor_])==bytes_[anchor_]) {
                if (matches(data+pos)) return pos;
                if (size()>=32 && ++checks>1+(pos-begin)/size()) return find_linear(data,pos,end);
            }
            if (size()>=32 && ++probes==128 && pos-begin<256) return find_linear(data,pos,end);
            pos += skip_[tail];
        }
        return std::string_view::npos;
    }

#if defined(DFA_SEARCH_TARGET_AVX2)
    std::size_t find_avx2(const std::uint8_t *data, std::size_t pos, std::size_t end) const {
        const auto first=pos;
        std::size_t compared=0;
        while (auto mask = avx2_candidates(data, pos, end, anchor_, bytes_[0], bytes_[anchor_], ignore_case_)) {
            if (dense_candidates(size(),mask,pos-first,compared)) return find_linear(data,pos,end);
            while (mask) {
                const auto candidate = pos + std::countr_zero(mask);
                if (matches(data + candidate))
                    return candidate;
                mask &= mask - 1;
            }
            pos += 32;
        }
        return find_scalar(data, pos, end);
    }
#endif
    std::vector<std::uint8_t> bytes_, exact_, fold_mask_;
    std::array<std::size_t, 256> skip_{};
    std::size_t anchor_ = 0, period_ = 0;
    std::size_t split_=0,jump_=1,known_=0;
    bool ignore_case_,projected_=false,unit_factor_=false;
};

// Scan both encodings in file order. Offsets passed to match are relative to
// bytes; next contains the earliest eligible file offset for each pattern.
template<class Match>
bool visit_pair(std::span<const std::uint8_t> bytes, std::size_t base, std::size_t pos, std::size_t stop,
                const std::array<const Pattern *, 2> &patterns, std::span<const std::size_t, 2> next,
                bool ignore_case, Match match) {
#if defined(DFA_SEARCH_TARGET_AVX2)
    const auto longest = std::max(patterns[0]->size(), patterns[1]->size());
    if (patterns[0]->size() && patterns[1]->size() && longest<=bytes.size() && has_search_avx2()) {
        const auto last = std::min(stop, bytes.size() - longest + 1);
        const auto a = patterns[0]->anchors(), b = patterns[1]->anchors();
        const auto first=pos;
        std::size_t compared=0;
        while (pos < last) {
            auto lanes = avx2_pair_candidates(bytes.data(), pos, last, a, b, ignore_case);
            if (!lanes || dense_candidates(longest,lanes,pos-first,compared))
                break;
            while (lanes) {
                const auto lane = pos + std::countr_zero(lanes);
                for (unsigned k = 0; k < 2; ++k)
                    if (base + lane >= next[k] && patterns[k]->matches(bytes.data() + lane) &&
                        match(k, lane))
                        return true;
                lanes &= lanes - 1;
            }
            pos += 32;
        }
    }
#else
    (void)ignore_case;
#endif
    std::array<std::size_t, 2> positions;
    for (unsigned k = 0; k < 2; ++k)
        positions[k] = patterns[k]->find(bytes, std::max(base + pos, next[k]) - base, stop);
    while (true) {
        const unsigned k = positions[1] < positions[0];
        const auto hit = positions[k];
        if (hit == std::string_view::npos)
            return false;
        if (match(k, hit))
            return true;
        const auto advance=patterns[k]->projected() ? std::max(base+hit+1,next[k])-base :
            hit+patterns[k]->size();
        positions[k]=patterns[k]->find(bytes,advance,stop);
    }
}
} // namespace dfa::search_detail
