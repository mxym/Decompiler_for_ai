#pragma once
#include "native_xref_probes.hpp"
#include <memory>
#include <vector>

namespace dfa::native::xref {

// A plan is a sequence of independent read_switch calls against consecutive
// versions of one owner's table set. The foreground can consume each result
// at most once. It still has to verify label boundaries and add all edges.
struct SwitchPlan {
    using Key=std::uint64_t;
    using Word=std::uint32_t;
    Key owner=0,id=0;
    std::size_t table_bytes=0,reserved=0;
    std::vector<SwitchPath> paths;
    SwitchBatch::Tables tables;

    std::size_t storage() const {
        return sizeof(SwitchPlan)+8*sizeof(void *)+paths.capacity()*sizeof(SwitchPath)+table_bytes;
    }
    void seal() {
        std::ranges::sort(paths,{},&SwitchPath::jump);
    }
    bool take(Key trail,std::size_t known,std::span<const Word> ips,
              std::optional<SwitchTable> &answer,Key &ticket);
};

// All mutable scheduling state belongs to a single trace. The queue and
// its workers are released before the ordinary retry phase.
class SwitchAhead {
    struct State;
    std::unique_ptr<State> state;
    bool closed=false;
public:
    SwitchAhead();
    ~SwitchAhead();
    void start(const Image &image,SwitchFacts &facts);
    void finish();
    bool take(std::uint64_t owner,std::uint64_t trail,std::size_t known,
              std::span<const std::uint32_t> ips,std::optional<SwitchTable> &out,std::uint64_t &ticket);
};
} // namespace dfa::native::xref
