#include "native_xref_index.hpp"
#include <algorithm>
#include <array>
#include <random>

bool check_xref_offsets() {
    using namespace dfa::native::xref;
    for (unsigned shift : {0u, 8u, 16u, 19u}) {
        for (bool linear : {false, true}) {
            std::vector<Bucket> buckets(1);
            EncodedIndex index;
            std::vector<std::uint32_t> targets, sources;
            std::uint32_t target = 0x100;
            for (unsigned i = 0; i < 300; ++i) {
                // The variable gaps include one three-byte gap in a full
                // group and two-byte gaps in the final short group.
                auto gap = linear ? 5u : 3u;
                if (!linear && i % 11 == 1) gap = 149;
                if (!linear && i == 71) gap = 17000;
                target += gap;
                const auto source = 0x70000000u + (((i * 139) & 255u) << shift);
                buckets[0].push_back((std::uint64_t(target) << 35) | (std::uint64_t(source) << 3) | 3);
                targets.push_back(target);
                sources.push_back(source);
            }
            index.stats.edges = targets.size();
            if (!index.flush(buckets, static_cast<std::uint32_t>(targets.size()), true)) return false;
            for (std::size_t i = 0; i < targets.size(); ++i) {
                const auto answer = index.find(targets[i], 2, 0);
                if (answer.limited || answer.lines.size() != 1 || answer.lines[0].rva != sources[i] ||
                    answer.lines[0].text != "address" || !index.find(targets[i] - 1, 1, 0).lines.empty())
                    return false;
            }
        }
    }
    // Non-byte widths cross different word boundaries. A late non-divisible
    // source invalidates the sampled stride even though the minimum and
    // maximum still lie on it.
    for (unsigned bits : {3u, 7u, 9u, 13u, 17u, 20u, 23u, 27u, 31u}) {
        const auto maximum = (std::uint32_t{1} << bits) - 1;
        const auto scale = bits > 29 ? 1u : 7u;
        const auto low = UINT32_MAX - maximum * scale;
        for (bool outlier : {false, true}) {
            std::mt19937 random(bits);
            std::vector<Bucket> buckets(1);
            EncodedIndex index;
            std::array<std::uint32_t, 253> sources;
            for (unsigned i = 0; i < sources.size(); ++i) {
                auto value = static_cast<std::uint32_t>(random()) & maximum;
                if (i < 2) value = i ? maximum : 0;
                sources[i] = low + value * scale;
                if (outlier && i == 241) sources[i] = low + 1;
                buckets[0].push_back((std::uint64_t(4 * i) << 35) | (std::uint64_t(sources[i]) << 3) | 4);
            }
            index.stats.edges = sources.size();
            if (!index.flush(buckets, static_cast<std::uint32_t>(sources.size()), true)) return false;
            for (unsigned i = 0; i < sources.size(); ++i) {
                const auto answer = index.find(4 * i, 1, 0);
                if (answer.limited || answer.lines.size() != 1 || answer.lines[0].rva != sources[i] ||
                    answer.lines[0].text != "memory") return false;
            }
        }
    }
    return true;
}

bool check_xref_pages() {
    using namespace dfa::native::xref;
    constexpr std::array labels{"call", "jump", "branch"};
    std::mt19937 random(41);
    for (unsigned runs : {2u, 3u, 7u, 19u}) {
        EncodedIndex index;
        std::vector<Bucket> buckets(1);
        std::array<Bucket, 3> expected;
        for (unsigned run = 0; run < runs; ++run) {
            const std::uint32_t count = run % 5 == 0 ? 17 : 991 + random() % 2000;
            for (std::uint32_t i = 0; i < count; ++i) {
                const unsigned target = random() % expected.size();
                // Include identical keys across runs, interleaved high RVAs,
                // and disjoint source ranges with several kinds per address.
                std::uint32_t source = 17;
                unsigned kind = 0;
                if (target) {
                    source = target == 1 ? UINT32_MAX - random() % 4096 : run * 4096 + random() % 1024;
                    kind = random() % labels.size();
                }
                const auto key = (std::uint64_t(source) << 3) | kind;
                expected[target].push_back(key);
                buckets[0].push_back((std::uint64_t(0x800 + target) << 35) | key);
            }
            index.stats.edges += count;
            if (!index.flush(buckets, count, run + 1 == runs)) return false;
        }
        for (unsigned target = 0; target < expected.size(); ++target) {
            auto &keys = expected[target];
            std::sort(keys.begin(), keys.end());
            const auto size = static_cast<std::uint32_t>(keys.size());
            std::vector<std::uint32_t> skips{0, 1, 254, 255, 256, 257, size / 2, size - 1, size, UINT32_MAX};
            for (unsigned i = 0; i < 64; ++i) skips.push_back(random() % size);
            for (auto skip : skips) {
                const auto limit = 1u + random() % 35;
                const auto answer = index.find(0x800 + target, limit, skip);
                const auto count = std::min<std::uint32_t>(limit, size - std::min(skip, size));
                if (answer.lines.size() != count || answer.limited != (std::uint64_t(skip) + count < size))
                    return false;
                for (std::uint32_t i = 0; i < count; ++i) {
                    const auto key = keys[skip + i];
                    if (answer.lines[i].rva != (key >> 3) || answer.lines[i].text != labels[key & 7]) return false;
                }
            }
        }
    }
    return true;
}
