#pragma once
#include "dfa/sha256.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#include <new>
#include <span>
#include <string>

namespace dfa {
// File and search indexes must identify exactly the same byte stream.
// Each worker hashes just its owned leaf, never the context or halo. The
// root includes the ASCII hex digests in increasing file order.
class ContentStamp {
public:
    static constexpr std::size_t leaf_size=512u<<10;
    static constexpr std::size_t hex_size=64;
    static std::string prefix(std::size_t size) {
        return "content-512k-v1:"+std::to_string(size)+":";
    }
    struct Leaf {
        std::array<std::uint8_t,hex_size> hex{};
        std::size_t length=0;
        static Leaf finish(const Sha256Hasher &hash,std::size_t size) {
            const auto digest=hash.finish();
            Leaf result;
            if (digest.size()==result.hex.size()) {
                std::copy(digest.begin(),digest.end(),result.hex.begin());
                result.length=size;
            }
            return result;
        }
        static Leaf from(std::span<const std::uint8_t> bytes) noexcept {
            try {
                Sha256Hasher hash;
                hash.update(bytes);
                return finish(hash,bytes.size());
            } catch (const std::bad_alloc &) {
                return {};
            }
        }
    };
    explicit ContentStamp(std::size_t size):size_(size) {}
    std::size_t next() const {return ordered_ ? received_ : size_;}
    void append(std::size_t offset,const Leaf &leaf) {
        if (!ordered_ || offset!=received_ || offset>=size_ ||
            leaf.length!=std::min(leaf_size,size_-offset)) {
            ordered_=false;
            return;
        }
        root_.update(leaf.hex);
        received_+=leaf.length;
    }
    std::string finish(std::size_t expected) const {
        if (!ordered_ || !size_ || received_!=size_ || expected!=size_) return {};
        return prefix(size_)+root_.finish();
    }
private:
    Sha256Hasher root_;
    std::size_t size_,received_=0;
    bool ordered_=true;
};
} // namespace dfa
