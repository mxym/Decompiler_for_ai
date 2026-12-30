#pragma once
#include "native_integer.hpp"
#include "native_conditions.hpp"
#include <algorithm>

namespace dfa::native::guard_range {
// The caller proves that both comparisons consume the same bits and
// that dropping the second evaluation cannot discard an observation.
struct Test {
    ZydisMnemonic branch;
    std::uint64_t limit;
    bool inverted=false;
};

// A comparison selects a circular half-open interval. Equal endpoints
// encode the empty set or its complement, even at 64 bits. A prior
// add/sub shifts both endpoints without having to linearize signed wrap.
using U=std::uint64_t;
struct Interval {
    U first,end;
    bool inverted;
    void translate(U bias,U mask) {
        first=(first+bias)&mask;
        end=(end+bias)&mask;
    }
};
inline std::optional<Interval> interval(Test t,U mask) {
    using namespace xref::conditions;
    const auto value=t.limit&mask;
    auto cc=jump_code(t.branch);
    if (!value && (cc==8 || cc==9)) cc+=4;
    const auto r=ordered_range(cc,value,mask);
    if (!r) return {};
    if (r->first>r->last) return Interval{r->rotation,r->rotation,t.inverted};
    const bool full=!r->first && r->last==mask;
    return Interval{r->first^r->rotation,((r->last^r->rotation)+1)&mask,
                    (full!=r->exclude)!=t.inverted};
}

struct Split {unsigned begin,end,yes,no;};

// Sweep the endpoints once. The live bitset gives all comparisons true
// on a segment. A row tests a disjunction of its own physical guards.
// Keep zero and the sign cut for both signed and unsigned enumeration.
template<std::size_t Limit>
unsigned partition(U mask,const std::array<Interval,Limit> &tests,unsigned count,
                   const std::array<Split,Limit> &nodes,unsigned size,
                   std::array<U,2*Limit+2> &cuts,std::array<unsigned,2*Limit+2> &outcomes) {
    static_assert(Limit<=64);
    if (!size || size>Limit || count>Limit) return 0;
    struct Change { U key,toggle; };
    const auto sign=(mask>>1)+1;
    std::array<Change,2*Limit+2> events;
    events[0]={0,0};
    events[1]={sign,0};
    U active=0;
    bool chain=true;
    for (unsigned i=0;i<count;++i) {
        const auto [first,end,inverted]=tests[i];
        const auto bit=U{1}<<i;
        events[2*i+2]={first,bit};
        events[2*i+3]={end,bit};
        if ((first>end)!=inverted) active|=bit; // state at mask
        chain&=!inverted && ((end-first)&mask)==1;
    }
    std::array<U,Limit> groups;
    unsigned consumed=0;
    for (unsigned i=0;i<size;++i) {
        const auto [first,end,yes,no]=nodes[i];
        if (first>=end || end>count) return 0;
        groups[i]=fixed_width::low(end-first)<<first;
        chain&=first==consumed && yes==Limit && no==(i+1==size ? Limit+1 : i+1);
        consumed=end;
    }
    chain&=consumed==count;
    const auto length=2*count+2;
    std::sort(events.begin(),events.begin()+length,[](auto a,auto b){return a.key<b.key;});
    unsigned n=0;
    for (unsigned i=0;i<length;) {
        const auto at=events[i].key;
        do active^=events[i++].toggle; while (i<length && events[i].key==at);
        unsigned id=0;
        if (chain) id=unsigned(Limit)+unsigned(!active);
        for (unsigned left=size;id<Limit;--left) {
            if (!left || id>=size) return 0;
            id=(active&groups[id]) ? nodes[id].yes : nodes[id].no;
        }
        const auto exit=id-unsigned(Limit);
        if (exit>Limit) return 0;
        if (chain && n && at!=sign && outcomes[n-1]==exit) continue;
        cuts[n]=at;
        outcomes[n++]=exit;
    }
    return n;
}

inline std::optional<Test> merge(unsigned width,Test a,Test b,bool conjunction) {
    if (width!=8 && width!=16 && width!=32 && width!=64) return {};
    const auto mask=fixed_width::low(width),sign=U{1}<<(width-1);
    const auto x=interval(a,mask),y=interval(b,mask);
    if (!x || !y) return {};
    const std::array<Split,2> nodes{{{0,1,conjunction ? 1u : 2u,conjunction ? 3u : 1u},{1,2,2,3}}};
    std::array<U,6> cuts;
    std::array<unsigned,6> targets;
    const auto n=partition(mask,std::array{*x,*y},2,nodes,2,cuts,targets);
    // A single test has one rising and one falling boundary. Preserve
    // constant guards so that both inputs remain observed.
    std::optional<U> start,end;
    for (unsigned i=0;i<n;++i) {
        if (targets[i]==targets[i ? i-1 : n-1]) continue;
        auto &boundary=targets[i] ? end : start;
        if (boundary) return {};
        boundary=cuts[i];
    }
    if (!start || !end) return {};
    if (((*start+1)&mask)==*end) return Test{ZYDIS_MNEMONIC_JZ,*start};
    if (((*end+1)&mask)==*start) return Test{ZYDIS_MNEMONIC_JNZ,*end};
    if (!*start) return Test{ZYDIS_MNEMONIC_JB,*end};
    if (!*end) return Test{ZYDIS_MNEMONIC_JNB,*start};
    if (*start==sign) return Test{ZYDIS_MNEMONIC_JL,*end};
    if (*end==sign) return Test{ZYDIS_MNEMONIC_JNL,*start};
    return {};
}
} // namespace dfa::native::guard_range
