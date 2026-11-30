#pragma once

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstring>
#include <span>
#include <string_view>
#include <vector>

#include "search_avx2.hpp"

namespace dfa::search_detail {
class Pattern {
  public:
    Pattern(std::string_view text, bool ignore_case, bool wide) : ignore_case_(ignore_case) {
        auto append = [&](std::uint8_t c, bool ascii) {
            bytes_.push_back(key(c));
            exact_.push_back(ascii ? key(c) : c);
            foldable_.push_back(ignore_case_ && ascii);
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
                    append(static_cast<std::uint8_t>(u), u < 128);
                    append(static_cast<std::uint8_t>(u >> 8), false);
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
    }

    std::size_t size() const { return bytes_.size(); }
    SearchAnchors anchors() const { return {anchor_, bytes_[0], bytes_[anchor_]}; }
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
    void append_gpu_word(std::vector<std::uint16_t> &out) const {
        for (std::size_t i = 0; i < size(); ++i)
            out.push_back(exact_[i] | (std::uint16_t(foldable_[i]) << 8));
    }
    bool matches(const std::uint8_t *at) const {
        if (!ignore_case_)
            return std::memcmp(at, bytes_.data(), size()) == 0;
        for (std::size_t i = 0; i < size(); ++i)
            if ((foldable_[i] ? key(at[i]) : at[i]) != exact_[i])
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
        if (has_search_avx2() && size() <= 256 && end - from >= 32)
            return find_avx2(data.data(), from, end);
#endif
        return find_scalar(data.data(), from, end);
    }

  private:
    std::uint8_t key(std::uint8_t c) const {
        return ignore_case_ && c >= 'A' && c <= 'Z' ? static_cast<std::uint8_t>(c + 32) : c;
    }

    std::size_t find_scalar(const std::uint8_t *data, std::size_t pos, std::size_t end) const {
        while (pos < end) {
            const auto tail = key(data[pos + size() - 1]);
            if (tail == bytes_.back() && matches(data + pos))
                return pos;
            pos += skip_[tail];
        }
        return std::string_view::npos;
    }

#if defined(DFA_SEARCH_TARGET_AVX2)
    std::size_t find_avx2(const std::uint8_t *data, std::size_t pos, std::size_t end) const {
        while (auto mask = avx2_candidates(data, pos, end, anchor_, bytes_[0], bytes_[anchor_], ignore_case_)) {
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
    std::vector<std::uint8_t> bytes_, exact_, foldable_;
    std::array<std::size_t, 256> skip_{};
    std::size_t anchor_ = 0;
    bool ignore_case_;
};
} // namespace dfa::search_detail
