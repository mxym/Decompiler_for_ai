#include "search_blocks.hpp"
#include <cstdio>

int main() {
    using namespace dfa::search_detail;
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
