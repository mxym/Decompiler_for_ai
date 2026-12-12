#include "search_blocks.hpp"
#include "search_extents.hpp"
#include <cstdio>

int main() {
    using namespace dfa::search_detail;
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
    BlockIndex index({},data.size(),{},0);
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
