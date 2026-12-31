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
    explicit Fixture(std::initializer_list<std::uint8_t> suffix,unsigned prefix=24) {
        std::vector<std::uint8_t> bytes(prefix,0x90);
        bytes.insert(bytes.end(),suffix);
        auto remaining=std::span<const std::uint8_t>(bytes);
        std::uint32_t ip=0x1000;
        while (!remaining.empty()) {
            auto &op=code.ops.try_emplace(ip).first->second;
            require(intel_decoder().read(remaining,op.ins,nullptr),"decode");
            BodyRow row{};
            row.rva=ip;
            body.rows.push_back(row);
            ip+=op.ins.length;
            const auto cat=op.ins.meta.category;
            if ((cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR) && op.ins.raw.imm[0].is_relative) {
                op.direct=static_cast<std::uint32_t>(ip+op.ins.raw.imm[0].value.s);
                const auto it=code.ops.find(*op.direct);
                if (it!=code.ops.end()) {
                    op.destination=&it->second;
                    code.back_edge=true;
                }
            }
            remaining=remaining.subspan(op.ins.length);
        }
        code.bound=ip;
    }
    bool shown() { return cycle_rvas(code,body)[1]!=0; }
};

void cold_alternative() {
    for (auto incoming:{1u,2u}) {
        Fixture fixture({0x74,0x01,0xc3,0xc3},0);
        auto &code=fixture.code;
        auto &body=fixture.body;
        auto &gate=code.ops.at(0x1000);
        auto &hot=code.ops.at(0x1002);
        auto &cold=code.ops.at(0x1003);
        code.has_targets=true;
        gate.destination=&cold;
        cold.incoming=incoming;
        body.rows={
            {.rva=0x1000,.kind=BodyRowKind::Condition,.op=&gate},
            {.rva=0x1002,.kind=BodyRowKind::Statement,.op=&hot},
            {.rva=0x1003,.kind=BodyRowKind::Text,.op=nullptr,.text="L1003:"},
            {.rva=0x1003,.kind=BodyRowKind::Statement,.op=&cold},
        };
        body.alternatives.push_back(body.rows.back());
        body.compact_rows={0,1,2,body.rows.size()};
        const Image image{{}};
        compact_alternatives(image,code,body);
        require(body.view_size(true)==4,"cold alternative row count");
        require(body.rows.front().region==RegionForm::None,"physical guard preserved");
        if (incoming==1) {
            require(body.view_at(true,0).region==RegionForm::Taken,"alternative folded under its guard");
            require(body.view_at(true,1).op==&cold && body.view_at(true,1).indented==1,"alternative within arm");
            require(body.view_at(true,2).text=="}" && body.view_at(true,3).op==&hot,"exact arm continuation");
        } else {
            require(body.view_at(true,2).text=="L1003:" && body.view_at(true,3).op==&cold,
                    "shared cold entry preserved");
        }
    }
}
}

int main() {
    cold_alternative();
    const std::initializer_list<std::uint8_t> loop{0x01,0xd0,0xff,0xc9,0x75,0xfa,0xc3};
    Fixture memo(loop),early(loop,23);
    const auto pick=rich_cycle(memo.code,memo.body);
    require(pick && pick->rva==0x1018 && pick->text=="CFG cycle: back from +0x101c","third-page loop");
    const auto again=rich_cycle(memo.code,memo.body);
    require(memo.body.preview_cycle && again && again->text==pick->text,"same body");
    require(!rich_cycle(early.code,early.body) && early.body.preview_cycle && !rich_cycle(early.code,early.body),
            "already on next: retained negative result");
    require(!Fixture(loop,3).shown(),"short body");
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
}
