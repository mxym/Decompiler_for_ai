#pragma once
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <span>

namespace dfa::search_detail {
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
} // namespace dfa::search_detail
