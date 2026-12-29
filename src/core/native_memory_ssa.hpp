#pragma once
#include "native_register_ssa.hpp"
#include <algorithm>
#include <bit>
#include <map>

namespace dfa::native {

// Stack coordinates can be compared only inside the same known epoch.
// An untracked adjustment starts a new frame for subsequent local spills.
// Its offsets have no relation to parameters or the preceding allocation.
using StackEpoch=std::uint32_t;
struct MemoryUse {
    std::int64_t address;
    unsigned bits;
    StackEpoch epoch=0;
    std::int64_t end() const { return address+bits/8; }
};

enum class AliasClass { NoAlias, MayAlias, PartialAlias, MustAlias };
struct MemoryDef {
    // A negative length is an unknown write, zero is no write.
    std::int64_t address=0, bytes=0;
    int source=-1;
    std::uint16_t element_bytes=0;
    std::uint8_t stride_shift=0;
    bool vector_slice=false;
    bool all_below=false;
    // Even when a GPR walk cannot directly follow an XMM source,
    // a proven copy may supply literal bytes of a split reload.
    std::uint8_t vector_source=0;
    std::uint8_t fill_width=0;
    bool checked_fill=false;
    std::uint32_t pattern=0;
    // A call may write its own frame and a separate caller object.
    // Save the untouched gap as offsets within this clobber.
    std::uint32_t gap_start=0,gap_end=0;
    const char *fill_name() const {
        return checked_fill ? "__memset_chk" : fill_width==1 ? "memset" : "wmemset";
    }
    std::optional<std::uint64_t> filled(std::int64_t start,unsigned bits) const {
        if (!fill_width || !bits || bits>64 || (bits&7) ||
            start<address+gap_end || start+bits/8>address+bytes) return {};
        const auto first=static_cast<unsigned>((start-address-gap_end)%fill_width);
        std::uint64_t value=0;
        for (unsigned i=0;i<bits/8;++i) {
            const auto shift=8*((first+i)%fill_width);
            value|=std::uint64_t((pattern>>shift)&255)<<(8*i);
        }
        return value;
    }
    bool overlaps(std::int64_t start,std::int64_t end) const {
        if (!bytes || (!all_below && end<=address) || start>=address+bytes) return false;
        if (gap_end && start>=address+gap_start && end<=address+gap_end) return false;
        if (!stride_shift || start<=address) return true;
        // The possible writes start at address + k * stride. A query
        // in a gap only overlaps if it reaches into the next element.
        const auto stride=INT64_C(1)<<stride_shift;
        const auto phase=(start-address)&(stride-1);
        return phase<element_bytes || end-start>stride-phase;
    }
    StackEpoch epoch=0;
    static MemoryDef barrier() { return {0,-1}; }

    // MustAlias means a definite write covering every requested byte.
    // A gap, a strided family or an untracked epoch cannot supply bytes
    // from a previous assignment through a potential intervening store.
    AliasClass alias(const MemoryUse &use) const {
        if (!bytes) return AliasClass::NoAlias;
        if (bytes<0 || epoch!=use.epoch || !use.bits || (use.bits&7)) return AliasClass::MayAlias;
        if (!overlaps(use.address,use.end())) return AliasClass::NoAlias;
        if (stride_shift) return AliasClass::MayAlias;
        if (use.address<address || use.end()>address+bytes ||
            (gap_end && use.address<address+gap_end && use.end()>address+gap_start))
            return AliasClass::PartialAlias;
        return AliasClass::MustAlias;
    }
};

// Sparse 64-bit pointer spills, in one frame coordinate system. A missing
// key carries no stack dependency. A present key with an empty Value can
// still contain pointer bytes, but is never sufficient to restore a value.
// Unknown stores invalidate proofs without making old aliases disappear.
template<class Value>
class PointerSpills {
    using I64=std::int64_t;
    struct Cell {unsigned bytes; Value value;};
    std::map<I64,Cell> cells;
    static I64 first(I64 at) {return at<INT64_MIN+7 ? INT64_MIN : at-7;}
public:
    unsigned size() const {return unsigned(cells.size());}
    bool empty() const {return cells.empty();}
    Value load(I64 at) const {
        const auto it=cells.find(at);
        return it!=cells.end() && it->second.bytes==8 ? it->second.value : Value{};
    }
    bool reaches(const MemoryUse &read) const {
        for (auto it=cells.lower_bound(first(read.address));it!=cells.end() && it->first<read.end();++it)
            if (MemoryDef{it->first,it->second.bytes}.alias(read)!=AliasClass::NoAlias) return true;
        return false;
    }
    void forget_values(std::int64_t keep_first=0,std::int64_t keep_end=0) {
        for (auto &[at,cell]:cells)
            if (at<keep_first || at>keep_end-8 || cell.bytes!=8) cell.value={};
    }
    // Only definite overwrites remove possible dependencies. A partial
    // overwrite can destroy a proof while leaving pointer bytes behind.
    void store(const MemoryDef &write,bool pointer,Value value={},bool replaces=true) {
        const auto last=write.address+write.bytes;
        for (auto it=cells.lower_bound(first(write.address));it!=cells.end() && it->first<last;) {
            const auto overlap=write.alias({it->first,8*it->second.bytes});
            if (overlap==AliasClass::MustAlias && replaces) it=cells.erase(it);
            else {
                if (overlap!=AliasClass::NoAlias) it->second.value={};
                ++it;
            }
        }
        if (!pointer) return;
        for (auto at=write.address;at<last;at+=8) {
            const auto bytes=unsigned(std::min<I64>(8,last-at));
            const auto [it,fresh]=cells.try_emplace(at,bytes,replaces && write.bytes==8 ? value : Value{});
            if (!fresh) it->second.bytes=std::max(it->second.bytes,bytes);
        }
    }
    bool merge(const PointerSpills &other) {
        bool changed=false;
        for (auto &[at,cell]:cells) {
            if (cell.value==Value{}) continue;
            auto it=other.cells.find(at);
            if (it==other.cells.end() || cell.value!=it->second.value) {
                cell.value={};
                changed=true;
            }
        }
        for (const auto &[at,cell]:other.cells) {
            const auto [it,fresh]=cells.try_emplace(at,cell.bytes,Value{});
            if (!fresh && it->second.bytes>=cell.bytes) continue;
            it->second.bytes=cell.bytes;
            changed=true;
        }
        return changed;
    }
};

// The def chain for a single path stores only writes. The instruction
// number is still the original position in the caller's exact sequence.
class MemoryTrace {
public:
    struct Entry { unsigned position; MemoryDef write; };
    void append(unsigned pos,MemoryDef def) {
        if (def.bytes) definitions.push_back({pos,def});
    }
    void clear() { definitions.clear(); }
    std::size_t heap_bytes() const { return definitions.capacity()*sizeof(Entry); }
    std::span<const Entry> entries() const { return definitions; }
    std::span<const Entry> before(unsigned pos) const {
        const auto stop=std::ranges::lower_bound(definitions,pos,{},&Entry::position);
        return std::span(definitions.begin(),stop);
    }
    const MemoryDef &operator[](unsigned pos) const {
        const auto it=std::ranges::lower_bound(definitions,pos,{},&Entry::position);
        static const MemoryDef empty;
        return it!=definitions.end() && it->position==pos ? it->write : empty;
    }
    struct Match { int position=-1; AliasClass overlap=AliasClass::NoAlias; };
    Match reaching(unsigned pos,const MemoryUse &use,unsigned *work=nullptr) const {
        auto defs=before(pos);
        for (auto it=defs.rbegin();it!=defs.rend();++it) {
            if (work) {
                if (!*work) return {-1,AliasClass::MayAlias};
                --*work;
            }
            const auto overlap=it->write.alias(use);
            if (overlap!=AliasClass::NoAlias) return {static_cast<int>(it->position),overlap};
        }
        return {};
    }
    // Split only a single execution path. The consumer reports exactly
    // which bytes ceased to depend on an earlier value. A read-modify-
    // write may keep some or all of those inputs live.
    bool cover(unsigned pos,const MemoryUse &use,const auto &consume) const {
        if (!use.bits || use.bits>64 || use.bits%8) return false;
        unsigned needed=(1u<<(use.bits/8))-1;
        const auto defs=before(pos);
        for (auto it=defs.rbegin();it!=defs.rend();++it) {
            const auto &write=it->write;
            if (write.alias(use)==AliasClass::NoAlias) continue;
            unsigned touched=0;
            for (auto left=needed;left;left&=left-1) {
                const auto byte=std::countr_zero(left);
                const auto alias=write.alias({use.address+byte,8,use.epoch});
                if (alias==AliasClass::NoAlias) continue;
                if (alias!=AliasClass::MustAlias) return false;
                touched|=1u<<byte;
            }
            if (!touched) continue;
            const auto covered=consume(*it,touched);
            if (!covered) return false;
            needed&=~(*covered&touched);
            if (!needed) return true;
        }
        return false;
    }
private:
    std::vector<Entry> definitions;
};

// Use the same pruned phi construction for stack bytes as for register
// slices. An unknown or partial overlap kills the proof on that edge.
// Only a caller displaying individual byte fields may split the use.
class MemorySSA {
public:
    static BraunSSA::Step effect(const MemoryDef &write,const MemoryUse &use) {
        switch (write.alias(use)) {
        case AliasClass::NoAlias:return BraunSSA::Step::Pass;
        case AliasClass::MustAlias:return BraunSSA::Step::Write;
        default:return BraunSSA::Step::Barrier;
        }
    }
    MemorySSA(const FunctionCFG &cfg,std::uint32_t entry,unsigned before,unsigned &work,
              const MemoryUse &use,const auto &definition)
        : values(cfg,entry,before,work,[&](unsigned pos){ return effect(definition(pos),use); }) {}
    MemorySSA(const BraunSSA::View &view,unsigned &work,const MemoryUse &use,const auto &definition)
        : values(view,work,[&](unsigned pos){ return effect(definition(pos),use); }) {}
    BraunSSA::Sources sources() const { return values.sources(); }
    bool bounded() const { return values.bounded(); }
private:
    BraunSSA values;
};
} // namespace dfa::native
