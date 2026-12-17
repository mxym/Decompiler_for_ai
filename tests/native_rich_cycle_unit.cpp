#include "native_rich_cycle.hpp"
#include <stdexcept>

namespace {
using namespace dfa::native;

void require(bool ok,const char *name) {
    if (!ok) throw std::runtime_error(name);
}

// Decode instructions independently. Both arms of a recovered function may
// occupy adjacent addresses even when no control edge crosses the boundary.
struct Fixture {
    FunctionCode code{std::pmr::get_default_resource()};
    FunctionBody body;
    std::uint32_t entry;
    explicit Fixture(std::initializer_list<std::uint8_t> suffix,unsigned prefix=24,
                     std::uint32_t start=0x1000) : entry(start) {
        std::vector<std::uint8_t> bytes(prefix,0x90);
        bytes.insert(bytes.end(),suffix);
        auto remaining=std::span<const std::uint8_t>(bytes);
        std::uint32_t ip=entry;
        while (!remaining.empty()) {
            auto &op=code.ops.try_emplace(ip).first->second;
            require(intel_decoder().read(remaining,op.ins,nullptr),"decode");
            BodyRow row{};
            row.rva=ip;
            row.op=&op;
            body.rows.push_back(row);
            ip+=op.ins.length;
            const auto cat=op.ins.meta.category;
            if ((cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR) && op.ins.raw.imm[0].is_relative) {
                op.direct=static_cast<std::uint32_t>(ip+op.ins.raw.imm[0].value.s);
            }
            remaining=remaining.subspan(op.ins.length);
        }
        code.bound=ip;
        // Forward edges must be linked only after all instructions
        // have been decoded, as in the normal function walker.
        for (auto &[at,op]:code.ops) {
            if (!op.direct) continue;
            const auto it=code.ops.find(*op.direct);
            if (it==code.ops.end()) continue;
            op.destination=&it->second;
            code.back_edge|=*op.direct<at;
        }
    }
    bool shown() { return cycle_rvas(code,body,entry)[2]!=0; }
};
}

int main() {
    const std::initializer_list<std::uint8_t> loop{0x01,0xd0,0xff,0xc9,0x75,0xfa,0xc3};
    Fixture memo(loop),early(loop,23);
    const auto pick=rich_cycle(memo.code,memo.body,memo.entry);
    require(pick && pick->rva==0x1018 && pick->text=="CFG cycle: back from +0x101c","third-page loop");
    const auto again=rich_cycle(memo.code,memo.body,memo.entry);
    require(memo.body.preview_cycle && again && again->text==pick->text,"same body");
    require(!rich_cycle(early.code,early.body,early.entry) && early.body.preview_cycle && !rich_cycle(early.code,early.body,early.entry),
            "already on next: retained negative result");
    require(!Fixture(loop,3).shown(),"short body");
    // Two physical decoded loops and returns. One version reaches a
    // different prior continuation page; the adjacent control does not.
    Fixture two({0x90,0x90,0x75,0xfc,0xc3,
                 0x90,0x90,0x90,0x90,0x90,0x90,0x90,
                 0x90,0x75,0xfd,0xc3});
    // The synthetic opening line carries the same RVA but no op.
    // Replace one earlier padding row so that it falls just before the
    // old page divider and the actual instruction falls just after.
    two.body.rows.erase(two.body.rows.begin()+29);
    BodyRow opening{};
    opening.rva=0x1024;
    opening.text="do {";
    two.body.rows.insert(two.body.rows.begin()+34,opening);
    const auto first=rich_cycle(two.code,two.body,two.entry);
    const auto second=secondary_rich_cycle(two.body);
    require(first && first->rva==0x1018 && second && second->rva==0x1024,
            "separate continuation page retains both physical cycles");
    two.code.ops.at(0x1024).non_branch_entry=true;
    two.body.preview_cycle.reset();
    require(rich_cycle(two.code,two.body,two.entry) &&
            !secondary_rich_cycle(two.body),"alternate call landing adds no bookmark");
    Fixture adjacent({0x90,0x90,0x75,0xfc,0xc3,0x90,0x75,0xfd,0xc3});
    require(rich_cycle(adjacent.code,adjacent.body,adjacent.entry) &&
            !secondary_rich_cycle(adjacent.body),"same page adds no bookmark");
    Fixture zero({0xeb,0x06,0x01,0xd0,0xff,0xc9,0x74,0x07,
                  0x6b,0xd2,0x03,0x31,0xd0,0xeb,0xf3,0xc3},24,0);
    const auto natural=rich_cycle(zero.code,zero.body,zero.entry);
    require(natural && natural->rva==0x20 &&
            natural->text=="CFG cycle: entry +0x20; back from +0x25 to +0x1a","RVA-zero function entry");
    Fixture late(loop);
    for (unsigned i=0;i<late.body.rows.size();++i) late.body.compact_rows.push_back(i);
    late.body.compact_rows[0]=25;
    require(!late.shown(),"interior already on first page");
    late.body.compact_rows[0]=0;
    late.body.compact_rows[24]=26;
    require(!late.shown(),"header elided");
    late.body.alternatives.push_back(late.body.rows[24]);
    late.body.compact_rows[24]=late.body.rows.size();
    require(late.shown(),"actual rendered alternative");
    late.body.compact_rows.resize(24);
    require(!late.shown(),"short compact layout");

    Fixture invalid(loop);
    invalid.code.partial="unknown";
    require(!invalid.shown(),"partial");
    invalid.code.partial.clear();
    invalid.code.overlap=true;
    require(!invalid.shown(),"overlap");
    invalid.code.overlap=false;
    invalid.code.fragment=true;
    require(!invalid.shown(),"fragment");
    invalid.code.fragment=false;
    invalid.code.switches.try_emplace(0x1010);
    require(!invalid.shown(),"switch navigation already owns the preview");
    invalid.code.switches.clear();
    invalid.code.ops.erase(0x101a);
    require(!invalid.shown(),"gap");
    Fixture detached(loop);
    detached.code.ops.at(0x101c).destination=nullptr;
    require(!detached.shown(),"unconfirmed target");
    require(!Fixture({0xc3,0xeb,0xfd}).shown(),"backward jump to return");
    require(!Fixture({0xeb,0x02,0xeb,0xfc,0xc3}).shown(),"no continuous forward path");
    require(!Fixture({0xcd,0x80,0x75,0xfc,0xc3}).shown(),"interrupt");
    require(!Fixture({0x0f,0x0b,0x75,0xfc,0xc3}).shown(),"undefined opcode");
    require(!Fixture({0xe8,0,0,0,0,0x90,0x75,0xf8,0xc3}).shown(),"call followed by alignment");
    require(!Fixture({0x90,0xeb,0xfc}).shown(),"head on page two");
    // The structured loop pass has already confirmed a physical head/latch.
    // Fallback may cross the exact out-of-owner E8 on its normal edge.
    Fixture with_call({0x90,0xe8,0,1,0,0,0x90,0x75,0xf7,0xc3});
    auto &call=with_call.code.ops.at(0x1019);
    call.direct=0x111e;
    auto &head=with_call.code.ops.at(0x1018);
    head.loop_head=true;
    auto &latch=with_call.code.ops.at(0x101f);
    latch.loop_latch=true;
    require(with_call.shown(),"closed structural cycle via direct call fall-through");
    call.no_return=true;
    require(!with_call.shown(),"no fall-through after noreturn");
    call.no_return=false;
    call.direct=0x101e;
    require(!with_call.shown(),"no in-owner call entry");
    call.direct=0x111e;
    with_call.code.ops.at(0x101e).incoming=1;
    require(!with_call.shown(),"alternate path to interior");
    with_call.code.ops.at(0x101e).incoming=0;
    // Even otherwise valid proof may not create a bookmark for a row
    // that carries the head address only synthetically.
    with_call.body.rows[24].op=nullptr;
    require(!with_call.shown(),"hidden physical head");
}
