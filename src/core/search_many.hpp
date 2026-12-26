#pragma once
#include "search_pattern.hpp"
#include <unordered_map>

namespace dfa::search_detail {
#if defined(DFA_SEARCH_TARGET_AVX2)
// Classify the first four bytes of a batch into eight overlapping groups.
// For each pattern, choose the group whose accepted set of nibble tuples
// grows least. This limits accidental candidates without affecting coverage.
inline PrefixFilter pattern_filter(const std::vector<const Pattern *> &patterns,bool fold) {
    using Shape=std::array<std::uint16_t,8>;
    std::vector<Shape> shapes;
    shapes.reserve(patterns.size());
    for (const auto *p:patterns) {
        auto &s=shapes.emplace_back();
        s.fill(UINT16_MAX); // A short word leaves trailing positions unrestricted.
        const auto bytes=p->keys();
        for (std::size_t i=0;i<std::min<std::size_t>(4,bytes.size());++i) {
            const auto c=bytes[i];
            s[2*i]=1u<<(c>>4);
            s[2*i+1]=1u<<(c&15);
            if (fold && c>='a' && c<='z') s[2*i]|=1u<<((c-32)>>4);
        }
    }
    std::ranges::sort(shapes);
    std::array<Shape,8> groups{};
    std::array<std::uint64_t,8> sizes{};
    for (const auto &s:shapes) {
        std::size_t best=0;
        std::uint64_t growth=UINT64_MAX;
        for (std::size_t i=0;i<groups.size();++i) {
            std::uint64_t n=1;
            for (std::size_t j=0;j<s.size();++j) n*=std::popcount(unsigned(groups[i][j]|s[j]));
            if (n-sizes[i]<growth) {
                growth=n-sizes[i];
                best=i;
            }
        }
        for (std::size_t j=0;j<s.size();++j) groups[best][j]|=s[j];
        sizes[best]+=growth;
    }
    PrefixFilter f;
    const std::array tables{&f.first.a_high,&f.first.a_low,&f.first.b_high,&f.first.b_low,
                            &f.second.a_high,&f.second.a_low,&f.second.b_high,&f.second.b_low};
    for (unsigned i=0;i<groups.size();++i) for (unsigned j=0;j<tables.size();++j)
        for (unsigned k=0;k<16;++k) if (groups[i][j]&(1u<<k)) (*tables[j])[k]|=1u<<i;
    return f;
}
#endif

// Two bytes select a primary bucket. In a crowded bucket, two additional
// positions distinguish patterns that share long prefixes. Every surviving
// pattern is still compared in full, including its exact UTF-16 fold rules.
class ManyPatterns {
public:
    struct Range { std::uint32_t begin=0,end=0; };
    struct Group { Range ids; std::uint32_t a=UINT32_MAX,b=0; };
    static_assert(sizeof(Range)==8 && sizeof(Group)==16);
    unsigned prefix=16;
    bool singles=false;
    std::vector<std::uint32_t> primary=std::vector<std::uint32_t>(65536);
    std::vector<Group> groups{Group{}};
    // The leading 256 ranges hold one-byte patterns, indexed by first byte.
    std::vector<Range> ranges=std::vector<Range>(256);
    std::vector<std::uint32_t> ids;

    explicit ManyPatterns(const std::vector<const Pattern *> &patterns) {
        for (const auto *p:patterns) {
            if (p->size()==1) singles=true;
            else prefix=static_cast<unsigned>(std::min<std::size_t>(prefix,p->size()));
        }
        if (singles) prefix=2;
        std::unordered_map<unsigned,std::vector<std::uint32_t>> buckets;
        std::array<std::vector<std::uint32_t>,256> shorts;
        for (std::uint32_t id=0;id<patterns.size();++id) {
            const auto word=patterns[id]->keys();
            if (word.size()==1) shorts[word[0]].push_back(id);
            else buckets[(unsigned(word[prefix-2])<<8)|word[prefix-1]].push_back(id);
        }
        for (unsigned i=0;i<shorts.size();++i) ranges[i]=append(shorts[i]);
        for (const auto &[key,bucket]:buckets) {
            primary[key]=static_cast<std::uint32_t>(groups.size());
            auto &group=groups.emplace_back();
            if (bucket.size()>=8) distinguish(group,bucket,patterns);
            if (group.a==UINT32_MAX) group.ids=append(bucket);
        }
    }

    static unsigned hash(unsigned a,unsigned b) { return (a*31+b)&255; }
    std::span<const std::uint32_t> list(Range r) const { return std::span(ids).subspan(r.begin,r.end-r.begin); }
    template<class Key>
    Range candidates(unsigned gram,const std::uint8_t *at,std::size_t available,Key key) const {
        const auto &g=groups[primary[gram]];
        if (g.a==UINT32_MAX) return g.ids;
        if (std::max(g.a,g.b)>=available) return {};
        const auto byte=key(at[g.a]);
        return ranges[g.ids.begin+(g.a==g.b ? byte : hash(byte,key(at[g.b])))];
    }

private:
    Range append(const std::vector<std::uint32_t> &bucket) {
        const auto first=static_cast<std::uint32_t>(ids.size());
        ids.insert(ids.end(),bucket.begin(),bucket.end());
        return {first,static_cast<std::uint32_t>(ids.size())};
    }
    void distinguish(Group &group,const std::vector<std::uint32_t> &bucket,const std::vector<const Pattern *> &patterns) {
        auto length=patterns[bucket.front()]->size();
        for (const auto id:bucket) length=std::min(length,patterns[id]->size());
        const auto n=std::uint64_t(bucket.size());
        const auto all_pairs=n*(n-1)/2;
        auto score=all_pairs;
        unsigned a=0,b=0;
        // Measure collisions within the pattern set. Very long patterns sample
        // both ends and the body so setup stays bounded per requested keyword.
        const auto positions=static_cast<unsigned>(std::min<std::size_t>(length,256));
        const auto position=[&](unsigned i) -> unsigned {
            if (length<=256 || i<64) return i;
            if (i>=192) return static_cast<unsigned>(length-(256-i));
            return static_cast<unsigned>(64+(length-128)*(i-64)/128);
        };
        for (unsigned pass=0;pass<2;++pass) {
            if (pass) {
                if (score==all_pairs) return;
                b=a;
            }
            for (unsigned i=0;i<positions && score;++i) {
                const auto pos=position(i);
                std::array<std::uint32_t,256> frequencies{};
                std::uint64_t collisions=0;
                for (const auto id:bucket) {
                    const auto word=patterns[id]->keys();
                    const unsigned key=pass ? hash(word[a],word[pos]) : word[pos];
                    collisions+=frequencies[key]++;
                    if (collisions>=score) break;
                }
                if (collisions<score) {
                    score=collisions;
                    if (pass) b=pos; else a=pos;
                }
            }
        }
        std::array<std::vector<std::uint32_t>,256> bins;
        for (const auto id:bucket) {
            const auto word=patterns[id]->keys();
            bins[a==b ? word[a] : hash(word[a],word[b])].push_back(id);
        }
        group.a=a;
        group.b=b;
        group.ids.begin=static_cast<std::uint32_t>(ranges.size());
        for (const auto &bin:bins) ranges.push_back(append(bin));
    }
};
} // namespace dfa::search_detail
