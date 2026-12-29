#pragma once
#include "native_call_inputs.hpp"
#include "native_integer.hpp"

namespace dfa::native {
// One bit per byte. Keep the common first eight slots in the low
// word and split a store crossing the boundary without a wide shift.
struct StackMask {
    std::uint64_t low=0, high=0;
    constexpr StackMask(std::uint64_t low=0,std::uint64_t high=0):low(low),high(high) {}
    static StackMask bytes(std::int64_t first,unsigned count) {
        if (first<0 || first>=128 || count>64 || count>128-first) return {};
        const auto bits=fixed_width::low(count);
        if (first>=64) return {0,bits<<(first-64)};
        return {bits<<first,first+count>64 ? bits>>(64-first) : 0};
    }
    static StackMask arguments(const WinStackWidths &widths) {
        StackMask out;
        for (unsigned i=0;i<widths.size() && widths[i];++i)
            out|=bytes(8*i,widths[i]/8);
        return out;
    }
    explicit operator bool() const {return low || high;}
    bool operator==(const StackMask &) const=default;
    StackMask operator~() const {return {~low,~high};}
    StackMask operator&(StackMask v) const {return {low&v.low,high&v.high};}
    StackMask operator|(StackMask v) const {return {low|v.low,high|v.high};}
    StackMask &operator&=(StackMask v) {return *this=*this&v;}
    StackMask &operator|=(StackMask v) {return *this=*this|v;}
    unsigned slots() const {
        return high ? 8+(std::bit_width(high)+7)/8 : (std::bit_width(low)+7)/8;
    }
    std::uint8_t width(unsigned i) const {
        const auto used=unsigned((i<8 ? low : high)>>(8*(i%8)))&255u;
        return used ? static_cast<std::uint8_t>(8*std::bit_ceil(unsigned(std::bit_width(used)))) : 0;
    }
    // Holes, including between the two words, cannot establish a
    // contiguous prefix. Preserve the highest consumed byte per slot.
    bool layout(WinStackWidths &out) const {
        const unsigned count=slots();
        for (unsigned i=0;i<count;++i) {
            out[i]=width(i);
            if (!out[i]) return false;
        }
        return true;
    }
};
static_assert(WinStackWidths{}.size()==sizeof(StackMask));
} // namespace dfa::native
