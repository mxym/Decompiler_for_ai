#include "search_blocks.hpp"
#include "search_extents.hpp"
#include "search_launch.hpp"
#include <chrono>
#include <cstdio>
#include <random>

namespace {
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

bool check_literals() {
    using namespace dfa::search_detail;
    std::mt19937 random(314);
    std::array<std::uint8_t,320> buf{};
    for (unsigned shift=0;shift<32;++shift) {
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
    using namespace dfa::search_detail;
    // The same remaining region can finish too soon on a faster host.
    static_assert(!SearchLaunch::useful(1,1,40) && SearchLaunch::useful(20,1,40));
    static_assert(!SearchLaunch::useful(500,2,0) && !SearchLaunch::useful(500,0,2));
    if (!check_literals() || !check_byte_pairs() || !check_dense_pairs() || !check_capture_slice() ||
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
