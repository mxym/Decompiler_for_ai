#include "search_blocks.hpp"
#include "search_cache.hpp"
#include "search_extents.hpp"
#include "search_launch.hpp"
#include <chrono>
#include <cstdio>
#include <random>

namespace {
bool check_content_stamp() {
    using dfa::ContentStamp;
    constexpr auto block=ContentStamp::leaf_size;
    std::vector<std::uint8_t> data(block);
    for (std::size_t i=0;i<block;++i) data[i]=static_cast<std::uint8_t>(i);
    const auto first=ContentStamp::Leaf::from(data);
    const std::string tail="boundary-7";
    const auto last=ContentStamp::Leaf::from({reinterpret_cast<const std::uint8_t *>(tail.data()),tail.size()});
    const auto size=block+tail.size();
    ContentStamp complete(size),out_of_order(size),repeated(size),shortened(size);
    complete.append(0,first);
    if (!complete.finish(size).empty()) return false;
    complete.append(block,last);
    // Independently computed from Python hashlib, 2,048 copies of
    // bytes(range(256)) followed by the ten bytes "boundary-7".
    if (complete.finish(size)!="content-512k-v1:524298:"
        "11b6365e540c06e597d42e0224a1d1fcb31b2c3b217625058a18c3b20ee22e90") return false;
    out_of_order.append(block,last);
    out_of_order.append(0,first);
    repeated.append(0,first);
    repeated.append(0,first);
    repeated.append(block,last);
    shortened.append(0,last);
    shortened.append(block,last);
    return complete.finish(size+1).empty() && out_of_order.finish(size).empty() &&
        repeated.finish(size).empty() && shortened.finish(size).empty();
}

bool check_search_cache() {
    dfa::search_detail::SearchCache<unsigned> cache;
    *cache.replace(1,4,8,3)=101;
    *cache.replace(2,4,8,3)=102;
    if (*cache.find(1)!=101) return false;
    *cache.replace(3,3,8,3)=103;
    if (cache.find(2) || !cache.find(1) || *cache.find(3)!=103) return false;
    // Growing a tile should reclaim its own reservation before eviction.
    *cache.replace(3,4,8,3)=203;
    if (!cache.find(1) || cache.replace(3,9,8,3) || *cache.find(3)!=203) return false;
    *cache.replace(1,7,8,3)=301;
    if (cache.find(3) || cache.replace(4,1,8,0)) return false;
    cache.clear();
    for (unsigned i=0;i<20;++i) *cache.replace(i,1,8,3)=i;
    return !cache.find(16) && cache.find(17) && cache.find(18) && *cache.find(19)==19;
}

bool check_long_patterns() {
    using namespace dfa::search_detail;
    std::mt19937 random(481711);
    for (unsigned trial=0;trial<1024;++trial) {
        const auto n=32+random()%512,period=1+random()%19;
        const bool wide=trial%2,fold=(trial/2)%2;
        std::string text(n,'a');
        for (std::size_t i=0;i<text.size();++i)
            text[i]=i<period ? static_cast<char>('a'+random()%3) : text[i-period];
        std::vector<std::uint8_t> source(8192);
        const auto stride=wide ? 2u : 1u;
        for (std::size_t i=0;i<source.size();i+=stride) {
            source[i]=text[(i/stride)%period];
            if (fold && random()%2) source[i]-=32;
        }
        if (trial%3) text[random()%n]='z';
        const Pattern pattern(text,fold,wide);
        if (trial%5) {
            const auto at=random()%(source.size()-pattern.size());
            for (std::size_t i=0;i<text.size();++i) {
                source[at+stride*i]=text[i];
                if (wide) source[at+stride*i+1]=0;
            }
        }
        const auto begin=random()%97;
        const auto end=source.size()-pattern.size()+1-random()%97;
        auto reference=std::string::npos;
        for (std::size_t i=begin;i<end;++i) if (pattern.matches(source.data()+i)) {reference=i;break;}
        if (pattern.find(source,begin,end)!=reference) return false;
    }
    // UTF-16 bytes 41 and 61 can be different CJK characters. Only
    // actual Latin units are foldable, even in a long periodic lookup.
    for (bool be:{false,true}) for (unsigned variant=0;variant<72;++variant) {
        const auto n=32+variant*5;
        std::string word;
        std::vector<std::uint8_t> source(8192);
        for (std::size_t i=0;i<n;++i) {
            word+=variant%3 ? "A" : "";
            word+=i==n/2 ? "乁" : "乡";
        }
        const Pattern pattern(word,true,true,false,be);
        auto put=[&](std::size_t pos,unsigned cp) {
            source[pos+be]=static_cast<std::uint8_t>(cp);
            source[pos+!be]=static_cast<std::uint8_t>(cp>>8);
        };
        for (std::size_t i=0;i<source.size();i+=2) put(i,variant%3 && i%4==0 ? 'a' : 0x4e61);
        if (pattern.find(source,0,source.size())!=std::string::npos) return false;
        const auto at=5000+variant;
        auto pos=at;
        for (std::size_t i=0;i<n;++i) {
            if (variant%3) {put(pos,'a');pos+=2;}
            put(pos,i==n/2 ? 0x4e41 : 0x4e61);
            pos+=2;
        }
        if (pattern.find(source,0,at)!=std::string::npos || pattern.find(source,0,at+1)!=at) return false;
    }
    return true;
}

bool check_capture_misses() {
    using namespace dfa::search_detail;
    CapturedMisses history("week-total");
    // Split and rejoin proven-empty intervals, using an unaligned section
    // end. The final starts could still match in the whole module.
    history.remember(400,500,500,1000,19);
    history.remember(100,200,500,1000,19);
    if (history.through(123)!=200 || history.through(300)!=300 || history.through(450)!=481 ||
        history.through(482)!=482) return false;
    history.remember(200,400,1000,1000,19);
    if (history.through(100)!=481 || history.through(99)!=99) return false;
    history.remember(50,800,1000,1000,19);
    history.remember(800,1000,1000,1000,19);
    if (history.through(50)!=1000 || history.through(49)!=49) return false;
    // Even at capacity, intervening starts must stay eligible.
    for (std::size_t i=1000;i<2000;i+=2) history.remember(i,i+1,2000,2000,19);
    for (std::size_t i=1001;i<2000;i+=2)
        if (history.through(i)!=i) return false;
    return true;
}

bool check_capture_slice() {
    using namespace dfa::search_detail;
    constexpr auto step=LiteralIndex::step;
    // Reverse two physical runs. A further virtual gap consumes no slot
    // in the filter. Real matches are verified against each run elsewhere.
    dfa::DumpModule module;
    module.ranges={{0,3*step,3*step+71},{3*step,step,0},{4*step+31,2*step+71,step}};
    const CapturedLayout layout(module);
    if (layout.position(4*step+33)!=4*step+2 || layout.total!=6*step+71) return false;
    std::vector<std::uint8_t> data(layout.total);
    const std::string word="Ledger-42";
    std::copy_n(word.begin(),2,data.end()-2);
    std::copy(word.begin()+2,word.end(),data.begin());
    const LiteralQuery key(word);
    LiteralIndex index;
    if (!index.admit(0,data.size(),2u<<20)) return false;
    const auto selected=[&] {
        std::uint32_t mask=0;
        index.select(key,0,data.size(),[&](auto lo,auto hi){
            for (auto i=lo/step;i<=(hi-1)/step;++i) mask|=1u<<i;
        });
        return mask;
    };
    // Do not publish a clipped first block, or a last block missing one
    // byte of overlap. The real match crosses a record and a block.
    const auto origin=step+13,length=5*step+62-origin;
    index.observe_capture(data,layout,origin,length,0,length,key.kind,false);
    if (selected()!=0b1110111 || index.complete(data.size())) return false;
    index.observe_capture(data,layout,0,data.size(),0,data.size(),key.kind,false);
    return selected()==0b0000100 && index.complete(data.size());
}

bool check_dense_pairs() {
    using namespace dfa::search_detail;
    const std::string word="\xe8\x82\x80"; // Both encodings use consecutive high bytes.
    const LiteralQuery key(word,Pattern(word,false,false),Pattern(word,false,true));
    constexpr auto unit=LiteralIndex::step/4;
    std::vector<std::uint8_t> data;
    // Every possible low-half pair is present, as are many high-half
    // pairs. No two consecutive bytes have their high bits set.
    for (unsigned block=0;block<4;++block)
        for (unsigned j=0;j<128;++j) for (unsigned i=0;i<256;++i) {
            data.push_back(static_cast<std::uint8_t>(i));
            data.push_back(static_cast<std::uint8_t>(j));
        }
    // A short window of a larger artifact. Exercise each grid without
    // allocating the rest of the selection.
    data.resize(data.size()+LiteralIndex::overlap);
    const auto check=[&](std::size_t length,unsigned expected) {
        LiteralIndex index;
        if (!index.admit(0,length,2u<<20)) return false;
        index.observe(data,0,0,4*unit,length,[](auto){return true;},nullptr,false,key.kind);
        unsigned mask=0;
        index.select(key,0,4*unit,[&](auto lo,auto hi){
            for (auto i=lo/unit;i<hi/unit;++i) mask|=1u<<i;
        });
        return mask==expected && !index.complete(length,key.kind);
    };
    if (!key.byte_pairs() || !check(16u<<20,0) || !check(32u<<20,0) || !check(64u<<20,0)) return false;
    data[2*unit-1]=data[2*unit]=0x80;
    return check(16u<<20,0b0010) && check(32u<<20,0b0011) && check(64u<<20,0b1111);
}

bool check_byte_pairs() {
    using namespace dfa::search_detail;
    const std::string word="Ab\xc5\x81\xe4\x85\xa1[X]";
    const Pattern utf8(word,true,false),utf16(word,true,true);
    const LiteralQuery key(word,utf8,utf16);
    if (!key.byte_pairs()) return false;
    const std::array<std::uint8_t,14> wide{'a',0,'B',0,0x41,1,0x61,0x41,'[',0,'x',0,']',0};
    constexpr auto step=LiteralIndex::step;
    std::vector<std::uint8_t> data(5*step+73,0);
    const auto a=step-1,b=3*step-3;
    std::copy(word.begin(),word.end(),data.begin()+a);
    data[a]='a';
    std::copy(wide.begin(),wide.end(),data.begin()+b);
    const auto c=2*step-1,d=4*step-3;
    const LiteralQuery short_word("SKU");
    data[c]='S'; data[c+1]='k'; data[c+2]='u';
    data[d]='s'; data[d+2]='K'; data[d+4]='U';
    LiteralIndex index;
    const auto selects=[&](std::size_t at,const LiteralQuery &query) {
        bool result=false;
        index.select(query,0,data.size(),[&](auto lo,auto hi){result|=lo<=at && at<hi;});
        return result;
    };
    if (!index.admit(0,data.size(),2u<<20)) return false;
    auto any=[](auto){return true;};
    const LiteralQuery absent("a-different-word");
    // The ASCII index cannot reject Unicode. A partial second pass must
    // not reject an unseen block or either of the unaligned encodings.
    index.observe(data,0,0,data.size(),data.size(),any,nullptr);
    if (!index.complete(data.size()) || index.complete(data.size(),key.kind) ||
        !selects(4*step,key) || selects(4*step,absent)) return false;
    ParallelSearch workers;
    index.observe(data,0,0,data.size(),data.size(),[](auto at){return at!=4*step;},&workers,false,key.kind);
    if (index.complete(data.size(),key.kind) || !selects(a,key) || !selects(b,key) ||
        !selects(4*step,key) || selects(5*step,key) || selects(4*step,absent)) return false;
    index.observe(data,0,4*step,data.size(),data.size(),any,nullptr,false,key.kind);
    if (!index.complete(data.size(),key.kind) || selects(4*step,key) || selects(0,key)) return false;
    if (!selects(0,short_word) || index.complete(data.size(),short_word.kind)) return false;
    index.observe(data,0,0,data.size(),data.size(),any,nullptr,false,short_word.kind);
    if (!index.complete(data.size(),short_word.kind) || !selects(c,short_word) ||
        !selects(d,short_word) || selects(0,short_word) || !selects(b,key)) return false;
    // The first match is in the final quarter of the first coarse block.
    // Widening the selection must keep the smaller grid until eviction.
    if (!index.admit(0,4*LiteralIndex::span,2u<<20) || selects(0,key) || !selects(a,key)) return false;
    if (index.admit(LiteralIndex::span,2*LiteralIndex::span,0)) return false;
    if (index.bytes() || index.complete(data.size()) || index.complete(data.size(),key.kind) ||
        !selects(4*step,key) || !selects(4*step,absent)) return false;
    if (!index.admit(0,4*LiteralIndex::span,2u<<20)) return false;
    index.observe(data,0,0,data.size(),data.size(),any,nullptr,false,key.kind);
    return index.complete(data.size(),key.kind) && selects(0,key) && selects(a,key) && selects(b,key);
}

bool check_shared_literals() {
#if defined(DFA_SEARCH_TARGET_AVX2)
    using namespace dfa::search_detail;
    if (!has_search_avx2()) return true;
    constexpr auto step=LiteralIndex::step;
    std::mt19937 rng(10015);
    std::vector<std::uint8_t> bytes(3*step);
    for (auto &b:bytes) b=static_cast<std::uint8_t>('a'+rng()%7);
    const std::string term="QRS_long_token";
    for (std::size_t i=0;i<term.size();++i) {
        bytes[step-1+2*i]=0;
        bytes[step+2*i]=term[i];
        bytes[2*step+1+i]=term[i];
    }
    for (bool mixed:{false,true}) {
        if (mixed) std::fill_n(bytes.begin(),step/2,0);
        for (auto kind:{LiteralKind::Quads,LiteralKind::Triples}) {
            const auto other=kind==LiteralKind::Quads ? LiteralKind::Triples : LiteralKind::Quads;
            LiteralIndex index;
            if (!index.admit(0,bytes.size(),2u<<20)) return false;
            auto scan=[&](LiteralKind which) {
                index.observe(bytes,0,0,bytes.size(),bytes.size(),[](auto){return true;},nullptr,false,which);
            };
            scan(kind);
            if (!index.complete(bytes.size(),kind) || index.complete(bytes.size(),other)==mixed) return false;
            const auto charge=index.bytes();
            scan(other);
            if (!index.complete(bytes.size(),other) || (index.bytes()==charge)==mixed) return false;
            for (const auto &key:{LiteralQuery("QRS"),LiteralQuery(term)}) {
                bool wide=false,narrow=false;
                index.select(key,0,bytes.size(),[&](auto lo,auto hi) {
                    wide|=lo<=step && step<hi;
                    narrow|=lo<=2*step+1 && 2*step+1<hi;
                });
                if (!wide || !narrow) return false;
            }
            if (index.admit(LiteralIndex::span,2*LiteralIndex::span,0) || index.bytes() ||
                index.complete(bytes.size(),kind) || index.complete(bytes.size(),other)) return false;
        }
    }
#endif
    return true;
}

bool check_text_masks() {
    using namespace dfa::search_detail;
    for (const auto &r:unicode::folds) for (auto c=r.first;c<=r.last;c+=r.step) {
        const auto expected=static_cast<std::uint32_t>(std::int64_t(c)+r.delta);
        if (unicode::fold(c)!=expected || unicode::fold(expected)!=expected) return false;
    }
    if (unicode::fold(UINT32_MAX)!=UINT32_MAX) return false;

    // Short and long spellings of the same initial letter can require
    // different UTF-8 offsets. Keep exact-width matches at the vector tail.
    const std::pair<std::string_view,std::string_view> forms[]={
        {"\u0441\u0442\u0430","\u1c83\u1c84\u0410"},
        {"\u1c83\u1c84\u0410","\u0421\u0422\u0430"},
        {"\u212a\u017f\u00e9","kS\u00c9"},
        {"ks\u00c9","\u212a\u017f\u00e9"},
        {"caf\u00e9\u03b8","CAF\u00c9\u03f4"},
        {"\u4e41\u4e61\u4e62","\u4e41\u4e61\u4e62"},
        {"\U00010400ab","\U00010428AB"},
        {"\u00df","\u1e9e"},
    };
    constexpr auto step=LiteralIndex::step;
    std::mt19937 rng(901);
    std::vector<std::uint8_t> bytes(4*step);
    for (auto &c:bytes) c=static_cast<std::uint8_t>(0x80+rng()%9);
    unsigned which=0;
    struct Placement {
        LiteralQuery key;
        std::size_t at;
    };
    std::vector<Placement> inserted;
    for (const auto &[needle,spelling]:forms) {
        TextQuery text(needle,true);
        for (unsigned kind=0;kind<3;++kind) {
            const Pattern raw(spelling,false,kind!=0,false,kind==2);
            for (unsigned shift=0;shift<70;++shift) {
                std::vector<std::uint8_t> tail(shift,'.');
                tail.insert(tail.end(),raw.keys().begin(),raw.keys().end());
                const auto hit=text.find(tail,0,tail.size(),kind);
                if (!hit || hit.at!=shift || hit.size!=raw.size()) return false;
            }
            const auto at=(kind+1)*step-1-64*which;
            std::copy(raw.keys().begin(),raw.keys().end(),bytes.begin()+at);
            inserted.push_back({LiteralQuery(needle,text),at});
        }
        ++which;
    }
    for (auto kind:{LiteralKind::Triples,LiteralKind::Quads}) {
        LiteralIndex index;
        if (!index.admit(0,bytes.size(),2u<<20)) return false;
        index.observe(bytes,0,0,bytes.size(),bytes.size(),[](auto){return true;},nullptr,false,kind);
        bool filtered=false;
        for (const auto &item:inserted) {
            bool kept=false;
            std::size_t included=0;
            index.select(item.key,0,bytes.size(),[&](auto lo,auto hi) {
                kept|=lo<=item.at && item.at<hi;
                included+=hi-lo;
            });
            if (!kept) return false;
            filtered|=included<bytes.size();
        }
#if defined(DFA_SEARCH_TARGET_AVX2)
        if (has_search_avx2() && !filtered) return false;
#endif
    }
    return true;
}

bool check_literals() {
    using namespace dfa::search_detail;
    std::mt19937 random(314);
    std::array<std::uint8_t,320> buf{};
    for (unsigned shift=0;shift<32;++shift) {
        // Keep the projected payload of a BE word with no zero after
        // its final letter. Exercise both a complete vector and its tail.
        for (unsigned n:{3u,4u}) for (bool at_end:{false,true}) {
            std::array<std::uint8_t,128> big;
            big.fill(0xff);
            for (unsigned i=0;i<n;++i) {
                big[shift+2*i]=0;
                big[shift+2*i+1]=static_cast<std::uint8_t>('A'+i);
            }
            const auto bytes=std::span(big).first(at_end ? shift+2*n : big.size());
            LiteralBits expected,actual;
            expected.mark(LiteralQuery(n==3 ? "ABC" : "ABCD").hashes[0]);
            std::size_t start=0;
#if defined(DFA_SEARCH_TARGET_AVX2)
            if (has_search_avx2()) start=avx2_literal_bits(bytes.data(),bytes.size(),actual,n==3);
#endif
            if (n==3) actual.scalar<3>(bytes.subspan(start));
            else actual.scalar(bytes.subspan(start));
            if (actual.bits!=expected.bits) return false;
        }
        for (auto &b:buf) b=static_cast<std::uint8_t>(random());
        for (unsigned i=0;i<64;++i) {
            buf[shift+i]=static_cast<std::uint8_t>(32+(random()%95));
            buf[shift+96+2*i]=buf[shift+i];
            buf[shift+97+2*i]=0;
        }
        for (unsigned n=0;n<=buf.size();n+=3) for (bool triples:{false,true}) {
            auto data=std::span(buf).first(n);
            LiteralBits reference,fast;
            if (triples) reference.scalar<3>(data);
            else reference.scalar(data);
            std::size_t pos=0;
#if defined(DFA_SEARCH_TARGET_AVX2)
            if (has_search_avx2()) pos=avx2_literal_bits(data.data(),data.size(),fast,triples);
#endif
            if (triples) fast.scalar<3>(data.subspan(pos));
            else fast.scalar(data.subspan(pos));
            if (fast.bits!=reference.bits) return false;
#if defined(DFA_SEARCH_TARGET_AVX2)
            if (!triples && has_search_avx2()) {
                LiteralBits compact,scalar;
                auto add=[&](std::uint16_t h){scalar.bits[h>>6]|=UINT64_C(1)<<(h&63);};
                for (unsigned i=0;i+3<=n;++i) {
                    add(LiteralBits::compact_key(data.data()+i));
                    if (i+5<=n && !data[i+1] && !data[i+3])
                        add(LiteralBits::compact_key<2>(data.data()+i));
                }
                avx2_compact_bits(data,compact);
                if (compact.bits!=scalar.bits) return false;
            }
#endif
        }
    }
    if (LiteralQuery("Abcd").count!=1 || LiteralQuery("abc").kind!=LiteralKind::Triples ||
        !LiteralQuery("abc").active() || LiteralQuery("ab").active() ||
        LiteralQuery("abcd\x01").count || LiteralQuery("abc\xc3\xa9").count)
        return false;
    constexpr auto step=LiteralIndex::step;
    std::vector<std::uint8_t> data(5*step+159);
    const std::string word="Cross-Block-0123456789-abcdefghijklmnop";
    const auto a=step-1, b=3*step-2;
    for (std::size_t i=0;i<word.size();++i) {
        data[a+2*i]=static_cast<std::uint8_t>(word[i]);
        data[b+i]=static_cast<std::uint8_t>(word[i]);
    }
    LiteralIndex index;
    if (!index.admit(0,data.size(),2u<<20)) return false;
    auto known=[](std::size_t){return true;};
    auto selects=[&](std::size_t at) {
        bool present=false;
        index.select(LiteralQuery(word),13,data.size()-1,[&](auto first,auto last){present|=first<=at && at<last;});
        return present;
    };
    // An apparently empty block has only 62 bytes of lookahead. It must
    // stay unknown until the last byte of the 32nd wide character is visible.
    index.observe(std::span(data).first(step+62),0,0,step,data.size(),known,nullptr);
    if (index.bytes() || !selects(a)) return false;
    index.observe(data,0,0,step*4,data.size(),[](auto pos){return pos!=step;},nullptr);
    if (!selects(a) || !selects(b) || !selects(step+101) || selects(3*step+201) ||
        !selects(4*step+2) || index.complete(data.size())) return false;
    ParallelSearch pool;
    index.observe(data,0,0,data.size(),data.size(),known,&pool);
    const auto before=index.bytes();
    index.observe(data,0,0,data.size(),data.size(),known,&pool);
    if (!before || before!=index.bytes() || !index.complete(data.size()) || !selects(a) || !selects(b) ||
        selects(step+101) || selects(5*step+5)) return false;
    // Eviction restores unknown blocks. Requeue partly overlapping
    // mapped views before publishing anything to the next query.
    if (index.admit(LiteralIndex::span,2*LiteralIndex::span,0) || index.bytes() || !selects(step+101))
        return false;
    if (!index.admit(0,data.size(),2u<<20)) return false;
    index.observe(data,0,0,step*3,data.size(),known,nullptr,true);
    index.observe(data,0,step,data.size(),data.size(),known,nullptr,true);
    const auto timeout=std::chrono::steady_clock::now()+std::chrono::seconds(5);
    do {
        if (!selects(a) || !selects(b)) return false;
        index.collect();
        if (index.complete(data.size()))
            return index.bytes()==before && !selects(step+101) && !selects(5*step+5);
        std::this_thread::yield();
    } while (std::chrono::steady_clock::now()<timeout);
    return false;
}
}

int main() {
    if (!check_content_stamp()) {
        std::fputs("incomplete or incorrectly ordered content stamp\n",stderr);
        return 1;
    }
    using namespace dfa::search_detail;
    // The same remaining region can finish too soon on a faster host.
    static_assert(!SearchLaunch::useful(1,1,40) && SearchLaunch::useful(20,1,40));
    static_assert(!SearchLaunch::useful(500,2,0) && !SearchLaunch::useful(500,0,2));
    static_assert(!SearchLaunch::profitable(600,64u<<20,1u<<30));
    static_assert(!SearchLaunch::profitable(600,16u<<20,2u<<30));
    static_assert(!SearchLaunch::profitable(8,64u<<20,2u<<30));
    static_assert(SearchLaunch::profitable(120,64u<<20,2u<<30));
    if (!check_search_cache()) {
        std::fputs("search cache replacement or eviction mismatch\n",stderr);
        return 1;
    }
    if (!check_long_patterns()) {
        std::fputs("long pattern mismatch\n",stderr);
        return 1;
    }
    if (!check_text_masks()) {
        std::fputs("Unicode spelling or shared mask mismatch\n",stderr);
        return 1;
    }
    if (!check_literals() || !check_shared_literals() || !check_byte_pairs() || !check_dense_pairs() || !check_capture_slice() ||
        !check_capture_misses()) {
        std::fputs("literal mask mismatch or incomplete block exclusion\n",stderr);
        return 1;
    }
    // Force directory compaction. Thousands of small holes on both sides
    // must not invalidate or absorb the large gap between the two runs.
    SearchExtents<32> extents(1u << 24);
    for (auto base : {0u, 1u << 23})
        for (unsigned j = 0; j < 20000; ++j)
            extents.append(base + 4*j, base + 4*j + 2);
    if (extents.ranges.size()!=2 || extents.ranges.front().second!=79998 ||
        extents.ranges.back().first!=(1u << 23) || extents.ranges.back().second!=(1u << 23)+79998)
        return 1;
    // Only standalone ASCII letters fold. The low and high bytes of
    // U+0141 and U+4161 happen to look like letters as well.
    const Pattern mixed("Ab\xc5\x81\xe4\x85\xa1[X]",true,true);
    std::array<std::uint8_t,14> encoded{'a',0,'B',0,0x41,1,0x61,0x41,'[',0,'x',0,']',0};
    if (!mixed.matches(encoded.data())) return 1;
    for (auto i : {1,4,6,7,8,12,13}) {
        encoded[i]^=32;
        if (mixed.matches(encoded.data())) return 1;
        encoded[i]^=32;
    }
    BlockIndex empty({},0);
    empty.observe({},0,0,0);
    if (empty.count || empty.cacheable() || empty.load() || empty.has_blocks() || empty.select({},0,0))
        return 1;
    const auto step=BlockIndex::min_block;
    std::vector<std::uint8_t> data(3*step+29,'.');
    const std::string marker="reference";
    const auto offset=2*step-3;
    std::copy(marker.begin(),marker.end(),data.begin()+offset);
    // An empty backing path represents a live view without a persistent
    // identity. Each completed block should still filter later queries.
    BlockIndex index({},data.size());
    const std::array absent{index.query_mask(Pattern("missing",false,false))};
    const std::array present{index.query_mask(Pattern(marker,false,false))};
    index.observe(data,0,0,step);
    auto partial=index.select(absent,0,data.size());
    if (index.cacheable() || !partial || partial->bytes!=data.size()-step) {
        std::fputs("unobserved blocks must remain eligible\n",stderr);
        return 1;
    }
    index.observe(data,0,step,data.size());
    const auto none=index.select(absent,0,data.size()), found=index.select(present,0,data.size());
    if (!index.loaded() || !none || none->bytes || !found ||
        std::none_of(found->ranges.begin(),found->ranges.end(),[&](auto v){return v.first<=offset && offset<v.second;})) {
        std::fputs("in-memory block exclusions lost a cross-block match\n",stderr);
        return 1;
    }
    return 0;
}
