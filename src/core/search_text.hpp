#pragma once
#include "search_pattern.hpp"
#include "search_prefix.hpp"
#include "search_unicode.hpp"
#include <optional>
#include <string>

namespace dfa::search_detail {
struct TextHit {
    std::size_t at=std::string_view::npos,size=0;
    unsigned kind=0; // 0 narrow, 1 UTF-16LE, 2 UTF-16BE
    explicit operator bool() const {return at!=std::string_view::npos;}
    std::string_view encoding(bool ascii) const {
        return kind==1 ? "utf16le" : kind==2 ? "utf16be" : ascii ? "ascii" : "utf8";
    }
};

// Resolve the BOM once for the selected byte range. A tile's first two
// bytes are not a BOM, and a selection may begin on either alignment.
inline constexpr std::size_t wide_context=260;
struct ByteOrder {
    unsigned kind=0; // automatic, LE, BE or unknown
    bool odd=false;
    bool origin_odd=false;
    static ByteOrder detect(unicode::Bytes data,std::size_t offset=0,std::size_t origin=0) {
        const bool alignment=(offset^origin)&1;
        if (data.size()>=2) {
            if (data[0]==0xfe && data[1]==0xff) return {2,bool(offset&1),alignment};
            if (data[0]==0xff && data[1]==0xfe) return {1,bool(offset&1),alignment};
        }
        return {3,false,alignment};
    }
    bool aligned(unsigned encoding,std::size_t at) const {
        return kind==encoding && bool(at&1)==odd;
    }
};

// An ASCII UTF-16 payload without its outer zero has the same spelling in
// both byte orders. Always verify a complete physical encoding. Prefer a BOM,
// then bounded evidence from both ends of a zero-padded string. For an
// ambiguous byte span, use the requested order or the default LE spelling.
inline TextHit wide_payload(unicode::Bytes data,std::size_t at,std::size_t payload,ByteOrder order={},
                            unsigned requested=0) {
    if (!payload || at>=data.size() || payload>data.size()-at) return {};
    const auto after=at+payload;
    const bool le=after<data.size() && !data[after],be=at && !data[at-1];
    if (!le && !be) return {};
    const auto little=TextHit{at,payload+1,1};
    if (!be) return little;
    const auto big=TextHit{at-1,payload+1,2};
    if (!le) return big;
    constexpr std::size_t radius=128;
    auto printable=[](std::uint8_t c){return c>=32 && c<127;};
    auto first=at,last=after-1;
    while (first>=2 && at-first<radius && !data[first-1] && printable(data[first-2])) first-=2;
    while (data.size()-last>=3 && last+1-after<radius && !data[last+1] && printable(data[last+2])) last+=2;
    if (first>=3 && !data[first-1] && data[first-3]==0xfe && data[first-2]==0xff) return big;
    if (first>=2 && data[first-2]==0xff && data[first-1]==0xfe) return little;
    if (!order.kind) order=ByteOrder::detect(data);
    if (order.aligned(2,big.at)) return big;
    if (order.aligned(1,little.at)) return little;
    std::size_t before_zero=0,after_zero=0;
    while (before_zero<first && before_zero<radius && !data[first-before_zero-1]) ++before_zero;
    while (after_zero<data.size()-last-1 && after_zero<radius && !data[last+after_zero+1]) ++after_zero;
    if (before_zero<radius && after_zero<radius) {
        if ((before_zero&1) && !(after_zero&1) &&
            ((before_zero>=3 && after_zero>=2) || before_zero==first)) return big;
        if (!(before_zero&1) && (after_zero&1) && before_zero>=2 && after_zero>=3) return little;
        // With two bounded runs of even, word-sized padding, prefer the
        // physically aligned spelling. A single adjacent zero, clipped
        // bounds, and large all-zero extents cannot supply this evidence.
        if (before_zero>=2 && after_zero>=2 && !(before_zero&1) && !(after_zero&1) &&
            first>before_zero && data.size()-last-1>after_zero)
            return bool(first&1)==order.origin_odd ? little : big;
    }
    return requested==2 ? big : little;
}

inline bool ascii_text(std::string_view word) {
    return std::all_of(word.begin(),word.end(),[](unsigned char c){return c<128;});
}

// A run with a constant high byte can spell exactly the same code points
// one byte away in the opposite order. This also occurs outside ASCII, for
// example in Cyrillic text. Prefer LE only after verifying the other full
// byte span. A BOM or a well-delimited zero-padded string can select BE.
inline bool preferred_order(unicode::Bytes data,const TextHit &hit,ByteOrder order={},bool explicit_order=false) {
    if (!hit || !hit.kind || hit.size<2 || hit.at>=data.size() || hit.size>data.size()-hit.at) return true;
    const bool big=hit.kind==2;
    const auto bytes=data.subspan(hit.at,hit.size);
    const auto end=hit.at+hit.size;
    const auto constant=[&](std::size_t index) {
        for (auto i=index+2;i<bytes.size();i+=2)
            if (bytes[i]!=bytes[index]) return false;
        return true;
    };
    const bool earlier=hit.at && data[hit.at-1]==bytes[1] && constant(1);
    const bool later=end<data.size() && data[end]==bytes[0] && constant(0);
    if (!order.kind) order=ByteOrder::detect(data);
    // U+4E4E U+6868 spells exactly the same bytes in both orders. A
    // repeated code unit can also match one byte earlier or later. Honor
    // the selected BOM at its proper alignment before the LE tie-break.
    const auto symmetric=[&] {
        for (std::size_t i=0;i<bytes.size();i+=2) if (bytes[i]!=bytes[i+1]) return false;
        return true;
    };
    if (symmetric()) {
        if (hit.at>=2 && data[hit.at-2]==0xfe && data[hit.at-1]==0xff) return big;
        if (hit.at>=2 && data[hit.at-2]==0xff && data[hit.at-1]==0xfe) return !big;
        if (order.kind!=3 && (earlier || later || bool(hit.at&1)==order.odd))
            return order.aligned(hit.kind,hit.at);
        return explicit_order || !big;
    }
    if (!earlier && !later) return true;
    if (!(big ? bytes[0] : bytes[1]) && (big ? later : earlier))
        return wide_payload(data,hit.at+big,hit.size-1,order,explicit_order ? hit.kind : 0).kind==hit.kind;
    if (big && hit.at>=2 && data[hit.at-2]==0xfe && data[hit.at-1]==0xff) return true;
    if (!big && earlier && hit.at>=3 && data[hit.at-3]==0xfe && data[hit.at-2]==0xff) return false;
    if (order.aligned(2,hit.at+!big)) return big;
    if (order.aligned(1,hit.at-big)) return !big;
    return explicit_order || !big;
}

class FoldedText {
    using Bytes=unicode::Bytes;
    std::vector<std::uint32_t> word_;
    std::vector<std::size_t> border_;
    std::array<std::vector<Pattern>,3> anchors_;
    std::array<std::array<MaskedByte,2>,3> bytes_{};
    struct Prefix {
        std::uint64_t value=UINT64_MAX,varying=UINT64_MAX;
        void set(MaskedByte b) {
            if (b.offset>=sizeof(value)) return;
            const auto i=8*(std::endian::native==std::endian::little ? b.offset : sizeof(value)-1-b.offset);
            const auto keep=~(UINT64_C(255)<<i);
            value=(value&keep)|(std::uint64_t(b.value)<<i);
            varying=(varying&keep)|(std::uint64_t(b.varying)<<i);
        }
        bool possible(Bytes data,std::size_t at) const {
            if (data.size()-at<sizeof(value)) return true;
            std::uint64_t word;
            std::memcpy(&word,data.data()+at,sizeof(word));
            return (word|varying)==value;
        }
    };
    std::array<Prefix,3> prefixes_;
#if defined(DFA_SEARCH_TARGET_AVX2)
    std::optional<PrefixFilter> variable_filter_;
#endif
    std::array<std::size_t,2> distances_{};
    std::size_t maximum_=0;

    static std::string encode(std::uint32_t c) {
        std::string s;
        if (c<128) s+=static_cast<char>(c);
        else {
            const unsigned n=c<0x800 ? 1 : c<0x10000 ? 2 : 3;
            s+=static_cast<char>((n==1 ? 0xc0 : n==2 ? 0xe0 : 0xf0)|(c>>(6*n)));
            for (unsigned i=n;i;--i) s+=static_cast<char>(0x80|((c>>(6*(i-1)))&63));
        }
        return s;
    }

#if defined(DFA_SEARCH_TARGET_AVX2)
    // A rare longer spelling can end the common fixed-width prefix at
    // the first scalar. Enumerate just the first four bytes, so common
    // spellings retain a second character to probe. At most four levels.
    void variable_filter() {
        std::vector<PrefixShape> shapes;
        std::array<std::uint8_t,4> bytes{};
        const auto add=[&](const auto &self,std::size_t at,std::size_t used)->void {
            if (used==bytes.size() || at==word_.size()) {
                shapes.push_back(prefix_shape(std::span(bytes).first(used)));
                return;
            }
            const unicode::Variants variants(word_[at]);
            for (unsigned i=0;i<variants.count;++i) {
                const auto value=encode(variants.values[i]);
                const auto count=std::min(value.size(),bytes.size()-used);
                std::memcpy(bytes.data()+used,value.data(),count);
                self(self,at+1,used+count);
            }
        };
        add(add,0,0);
        variable_filter_=build_filter(shapes);
    }
#endif

    // A bit shared by every case spelling can be tested before decoding.
    // Prefer low bytes carrying character information to UTF-8 lead bytes
    // and common UTF-16 padding. Keep two different values when possible.
    struct BytePicker {
        std::array<MaskedByte,2> bytes{};
        std::array<unsigned,2> strength{};
        void offer(MaskedByte probe,unsigned score) {
            if (score>strength[0]) {
                std::swap(score,strength[0]);
                std::swap(probe,bytes[0]);
            }
            const auto rank=[&](MaskedByte b,unsigned quality) {
                return quality+(((b.value^bytes[0].value)&~(b.varying|bytes[0].varying)) ? 6u : 0u);
            };
            if (score && rank(probe,score)>=rank(bytes[1],strength[1])) {
                strength[1]=score;
                bytes[1]=probe;
            }
        }
        void add(const unicode::Variants &variants,bool wide,std::size_t offset,unsigned shortest,
                 std::array<Prefix,3> &prefixes) {
            std::array<std::uint8_t,4> common{255,255,255,255},combined{};
            for (unsigned j=0;j<variants.count;++j) {
                const auto cp=variants.values[j];
                if (wide) {
                    const std::uint32_t units=cp<0x10000 ? cp :
                        (0xd800+((cp-0x10000)>>10))|((0xdc00+(cp&1023))<<16);
                    for (unsigned i=0;i<shortest;++i) {
                        const auto b=static_cast<std::uint8_t>(units>>(8*i));
                        common[i]&=b;
                        combined[i]|=b;
                    }
                } else {
                    const auto encoded=encode(cp);
                    for (unsigned i=0;i<shortest;++i) {
                        const auto b=static_cast<std::uint8_t>(encoded[i]);
                        common[i]&=b;
                        combined[i]|=b;
                    }
                }
            }
            for (unsigned i=0;i<shortest;++i) {
                const auto varying=static_cast<std::uint8_t>(combined[i]^common[i]);
                const bool low=wide ? !(i&1) : i+1==shortest;
                const unsigned score=1+3*(8-std::popcount(varying))+(low ? 8 : 0)+(combined[i] ? 3 : 0);
                const MaskedByte b{offset+i,combined[i],varying};
                offer(b,score);
                prefixes[wide].set(b);
                if (wide) prefixes[2].set({b.offset^1,b.value,b.varying});
            }
        }
        auto selected() const {return strength[1] ? bytes : std::array{bytes[0],bytes[0]};}
    };

    // Start from a distinctive scalar anywhere in the fixed-width prefix.
    // An earlier scalar with multiple byte widths ends that prefix for
    // this encoding only. E.g. K and the Kelvin sign take 1 and 3 UTF-8
    // bytes but both occupy one UTF-16 unit. The chosen scalar itself may
    // have different widths. Each spelling gets its own exact probe.
    void choose_anchors() {
        std::array<std::size_t,2> prefix{};
        std::array<std::uint32_t,2> chosen{};
        std::array<unsigned,2> quality{};
        std::array<bool,2> fixed{true,true};
        std::array<BytePicker,2> picker;
        for (const auto key:word_) {
            const unicode::Variants variants(key);
            for (unsigned wide=0;wide<2;++wide) {
                if (!fixed[wide]) continue;
                unsigned shortest=4,longest=0;
                for (unsigned j=0;j<variants.count;++j) {
                    const auto cp=variants.values[j];
                    const unsigned n=wide ? (cp<0x10000 ? 2 : 4) :
                        (cp<128 ? 1 : cp<0x800 ? 2 : cp<0x10000 ? 3 : 4);
                    shortest=std::min(shortest,n);
                    longest=std::max(longest,n);
                }
                const auto score=8*shortest+(key>=128 ? 8 : 0)+4-variants.count;
                if (score>=quality[wide]) {
                    distances_[wide]=prefix[wide];
                    chosen[wide]=key;
                    quality[wide]=score;
                }
                picker[wide].add(variants,wide!=0,prefix[wide],shortest,prefixes_);
                fixed[wide]=shortest==longest;
                prefix[wide]+=shortest;
            }
            if (!fixed[0] && !fixed[1]) break;
        }
#if defined(DFA_SEARCH_TARGET_AVX2)
        if (!fixed[0] && prefix[0]<4 && has_search_avx2()) variable_filter();
#endif
        for (unsigned kind=0;kind<anchors_.size();++kind) {
            bytes_[kind]=picker[kind!=0].selected();
            if (kind==2) for (auto &probe:bytes_[kind]) probe.offset^=1;
            const unicode::Variants variants(chosen[kind!=0]);
            for (unsigned i=0;i<variants.count;++i)
                anchors_[kind].emplace_back(encode(variants.values[i]),false,kind!=0,false,kind==2);
        }
    }

    TextHit linear(Bytes data,std::size_t first,std::size_t end,unsigned kind) const {
        const auto stop=end+std::min(maximum_-1,data.size()-end);
        data=data.first(stop);
        std::size_t matched=0;
        for (auto pos=first;pos<stop;) {
            const auto c=unicode::fold(unicode::decode(data,pos,kind));
            while (matched && word_[matched]!=c) matched=border_[matched-1];
            if (word_[matched]!=c || ++matched!=word_.size()) continue;
            // A fold can change UTF-8 width. Walk back over validated scalar
            // boundaries on success instead of storing a ring of file offsets.
            auto begin=pos;
            for (auto i=matched;i;--i) {
                if (kind) {
                    begin-=2;
                    const auto high=data[begin+(kind==1)];
                    if ((high&0xfc)==0xdc) begin-=2;
                } else {
                    --begin;
                    while ((data[begin]&0xc0)==0x80) --begin;
                }
            }
            if (begin<end) return {begin,pos-begin,kind};
            break;
        }
        return {};
    }
public:
    explicit FoldedText(std::vector<std::uint32_t> word):word_(std::move(word)) {
        choose_anchors();
        border_.resize(word_.size());
        for (std::size_t i=1,matched=0;i<word_.size();++i) {
            while (matched && word_[matched]!=word_[i]) matched=border_[matched-1];
            matched+=word_[matched]==word_[i];
            border_[i]=matched;
        }
        maximum_=4*word_.size();
    }

    static std::optional<FoldedText> make(std::string_view word) {
        const Bytes data{reinterpret_cast<const std::uint8_t *>(word.data()),word.size()};
        std::vector<std::uint32_t> canonical;
        bool needs_folding=false;
        for (std::size_t pos=0;pos<word.size();) {
            const auto cp=unicode::decode(data,pos,0);
            if (cp==UINT32_MAX) return {};
            const auto key=unicode::fold(cp);
            if (!needs_folding && (key<128 ? unicode::extended_ascii[key] :
                                   (cp!=key || unicode::Variants(key).count>1))) needs_folding=true;
            canonical.push_back(key);
        }
        if (!needs_folding) return {};
        return FoldedText(std::move(canonical));
    }
    std::size_t maximum() const {return maximum_;}
    // Consecutive bytes shared under the compact table's OR-with-0x20
    // projection. Unknown widths leave all subsequent bits variable.
    Bytes compact_bytes(unsigned kind) const {
        const auto &prefix=prefixes_[kind];
        const auto *value=reinterpret_cast<const std::uint8_t *>(&prefix.value);
        const auto *varying=reinterpret_cast<const std::uint8_t *>(&prefix.varying);
        Bytes best;
        std::size_t begin=0;
        for (std::size_t i=0;i<sizeof(prefix.value);++i) {
            if (varying[i]&~0x20u) begin=i+1;
            else if (i+1-begin>best.size()) best=Bytes(value+begin,i+1-begin);
        }
        return best;
    }
    // One of these byte sequences must occur in the indexed lookahead.
    // Empty means there is no safe exclusion at this prefix length.
    template<class Add>
    void filters(unsigned kind,std::size_t prefix,const Add &add) const {
        const auto distance=distances_[kind!=0];
        if (distance>=prefix) {add(Bytes{});return;}
        for (const auto &probe:anchors_[kind])
            add(probe.keys().first(std::min(probe.size(),prefix-distance)));
    }
    TextHit find(Bytes data,std::size_t first,std::size_t end,unsigned kind) const {
        const auto [a,b]=bytes_[kind];
        const auto distance=std::max(a.offset,b.offset);
        if (distance>=data.size()) return {};
        end=std::min(end,data.size()-distance);
        if (first>=end) return {};
        std::size_t work=0;
        for (auto pos=first;pos<end;) {
            unsigned pending=0;
            auto advance=1u;
#if defined(DFA_SEARCH_TARGET_AVX2)
            if (end-pos>=32 && has_search_avx2()) {
                if (!kind && variable_filter_ && data.size()-pos>=35)
                    pending=avx2_prefix_candidates(data.data(),pos,std::min(end,data.size()-3),*variable_filter_);
                else pending=avx2_masked_candidates(data.data(),pos,end,a,b);
                if (!pending) continue;
                advance=32;
            } else
#endif
            {
                const auto *at=data.data()+pos;
                pending=a.accepts(at) && b.accepts(at);
            }
            while (pending) {
                const auto at=pos+std::countr_zero(pending);
                pending&=pending-1;
                if (!prefixes_[kind].possible(data,at)) continue;
                auto through=at;
                bool equal=true;
                for (auto expected:word_) {
                    ++work;
                    if (unicode::fold(unicode::decode(data,through,kind))!=expected) {equal=false;break;}
                }
                if (equal) return {at,through-at,kind};
                if (work>256+word_.size()+(at-first)/4) {
                    auto result=linear(data,at,end,kind);
                    if (kind && at+1<end) {
                        auto other=linear(data,at+1,std::min(result.at,end),kind);
                        if (other) return other;
                    }
                    return result;
                }
            }
            pos+=advance;
        }
        return {};
    }
};

// CPU fallback for alternate byte orders and single-scalar Unicode case
// equivalence. It returns actual byte widths even when a mapping changes the
// number of encoded bytes. Treat both byte orders of the same UTF-16 word
// as one non-overlapping sequence, independent from the narrow spelling.
class TextQuery {
    using Bytes=unicode::Bytes;
    std::array<std::optional<Pattern>,3> literal_;
    std::optional<FoldedText> folded_;
    bool ascii_,big_,little_;
    std::size_t maximum_=1;
public:
    TextQuery(std::string_view word,bool fold,bool big=false,bool little=false)
        : ascii_(ascii_text(word)),big_(big),little_(little) {
        if (fold && !ascii_) folded_=FoldedText::make(word);
        if (folded_) maximum_=folded_->maximum();
        else {
            if (!big && !little) literal_[0].emplace(word,fold,false);
            if (!big) literal_[1].emplace(word,fold,true,ascii_ && !little);
            if (!little && (big || !ascii_)) literal_[2].emplace(word,fold,true,false,true);
            for (const auto &p:literal_) if (p) maximum_=std::max(maximum_,p->width());
        }
    }
    bool extended() const {return big_ || little_ || !ascii_;}
    bool dynamic() const {return folded_.has_value();}
    const auto &literals() const {return literal_;}
    template<class Add>
    bool compact_forms(const Add &add) const {
        for (unsigned k=0;k<literal_.size();++k) {
            if ((big_ && k!=2) || (little_ && k!=1)) continue;
            if (!folded_ && !literal_[k]) continue;
            const auto bytes=folded_ ? folded_->compact_bytes(k) : literal_[k]->keys();
            if (bytes.size()<3) return false;
            add(bytes);
        }
        return true;
    }
    template<class Add>
    void filters(std::size_t prefix,const Add &add) const {
        for (unsigned k=0;k<literal_.size();++k) {
            if ((big_ && k!=2) || (little_ && k!=1)) continue;
            if (folded_) folded_->filters(k,prefix,add);
            else if (literal_[k] && literal_[k]->size())
                add(literal_[k]->keys().first(std::min(prefix,literal_[k]->size())));
        }
    }
    bool ascii() const {return ascii_;}
    std::size_t ahead() const {return maximum_-1;}
    // Worker windows do not have the order evidence from adjacent chunks.
    // A raw occurrence must survive the probe for ordered verification.
    bool candidate(Bytes data,std::size_t end) const {
        for (unsigned k=0;k<literal_.size();++k) {
            if ((big_ && k!=2) || (little_ && k!=1)) continue;
            if (folded_) {
                if (folded_->find(data,0,end,k)) return true;
            } else if (literal_[k] && literal_[k]->find(data,0,end)!=std::string_view::npos) return true;
        }
        return false;
    }
    TextHit find(Bytes data,std::size_t first,std::size_t end,unsigned kind,ByteOrder order={}) const {
        end=std::min(end,data.size());
        if (first>=end || (big_ && kind!=2) || (little_ && kind!=1)) return {};
        if (folded_) return folded_->find(data,first,end,kind);
        if (!literal_[kind]) return {};
        const auto &pattern=*literal_[kind];
        if (!pattern.projected()) return {pattern.find(data,first,end),pattern.size(),kind};
        const auto through=end+(end<data.size());
        for (auto pos=first;pos<through;) {
            pos=pattern.find(data,pos,through);
            if (pos==std::string_view::npos) break;
            const auto result=wide_payload(data,pos,pattern.size(),order);
            if (result && result.at>=first && result.at<end) return result;
            ++pos;
        }
        return {};
    }

    template<class Visit>
    bool visit(Bytes data,std::size_t first,std::size_t end,const Visit &accept,
               const std::array<std::size_t,3> &minimum={},ByteOrder order={}) const {
        std::array<TextHit,3> hits;
        for (unsigned k=0;k<hits.size();++k) hits[k]=find(data,std::max(first,minimum[k]),end,k,order);
        for (;;) {
            const auto it=std::min_element(hits.begin(),hits.end(),[](auto a,auto b){return a.at<b.at;});
            const auto hit=*it;
            if (!hit) return false;
            // Merge the physical candidates *before* deciding between
            // aliases. Eagerly discarding a long run in one byte order
            // used to rescan every overlapping copy before the first hit.
            const auto k=static_cast<unsigned>(it-hits.begin());
            if (k && (!ascii_ || big_ || little_) && !preferred_order(data,hit,order,big_ || little_)) {
                *it=find(data,hit.at+1,end,k,order);
                continue;
            }
            if (accept(hit.at,hit.size,hit.encoding(ascii_),hit.kind)) return true;
            const auto through=hit.at+hit.size;
            *it=find(data,through,end,k,order);
            if (k && hits[3-k].at<through) hits[3-k]=find(data,through,end,3-k,order);
        }
    }
};
} // namespace dfa::search_detail
