#include "native_stack_reads.hpp"
#include "native_call_path.hpp"
#include "native_entry_reads.hpp"
#include "native_function.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <climits>
#include <map>
#include <vector>

namespace dfa::native {
// A small, immutable description of the incoming bytes still
// present at direct calls. Each row belongs to the child's physical
// ordinal, each column to the original input. No caller address,
// literal, guessed count or pointer to a temporary CFG is retained.
struct WinReadLinks {
    struct Edge {
        std::uint32_t target=0;
        std::uint8_t possible=0;
        std::array<std::array<std::uint8_t,4>,4> integer{};
        std::array<std::array<std::uint16_t,4>,4> vector{};
    };
    std::vector<Edge> edges;
};

namespace {
using Byte=std::uint8_t;
using U32=std::uint32_t;
using Operand=ZydisDecodedOperand;
using Ins=ZydisDecodedInstruction;

constexpr int none=INT_MIN,unknown=INT_MIN+1;
constexpr int span=1<<25;
constexpr int base_slot=40;
constexpr int end_slot=base_slot+8*static_cast<int>(WinStackWidths{}.size());

int plus(int value,std::int64_t displacement) {
    if (value==none || value==unknown) return value;
    if (displacement < -span || displacement>span || value+displacement < -span || value+displacement>span)
        return unknown;
    return value+static_cast<int>(displacement);
}

// A word or a dword move may just transport the live low byte.
// Keep the source slots of each register lane until an actual use.
// Unlike entry liveness this is a may-set: any use on any arm has
// to fit in the caller's submission. AH is distinct from AL.
struct Copies {
    static_assert(WinStackWidths{}.size()<=16);
    static constexpr Byte lane[]={1,2,12,240};
    // Bits 0..15 track stack slots, bits 16..19 incoming GPRs.
    // The same copy, merge and partial-kill rules apply to both.
    std::array<U32,4> source{};
    bool operator==(const Copies &) const = default;
    void join(const Copies &other) {
        for (unsigned i=0;i<source.size();++i) source[i]|=other.source[i];
    }
    void kill(unsigned mask) {
        for (unsigned i=0;i<source.size();++i) if (lane[i]&mask) source[i]=0;
    }
    void load(unsigned slot,unsigned mask) {
        for (unsigned i=0;i<source.size();++i)
            if (lane[i]&mask) source[i]=1u<<slot;
    }
    void consume(WinEntryReads &reads,unsigned mask,bool direct=true) const {
        for (unsigned i=0;i<source.size();++i) {
            if (!(lane[i]&mask)) continue;
            for (auto m=source[i]&65535u;m;m&=m-1)
                reads.needed[std::countr_zero(m)]|=lane[i];
            if (direct) for (auto m=source[i]>>16;m;m&=m-1)
                reads.demanded[std::countr_zero(m)]|=static_cast<Byte>(lane[i]&mask);
        }
    }
};

// TEST and AND with an immediate cannot expose the masked-out bits,
// even through their flags. Treat all other arithmetic at its actual
// width. A mask in a high lane alone is not a low argument.
unsigned tested_bytes(const Ins &ins,const Operand *v) {
    if (ins.operand_count_visible!=2 || v[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
        (ins.mnemonic!=ZYDIS_MNEMONIC_TEST && ins.mnemonic!=ZYDIS_MNEMONIC_AND)) return 255;
    const auto bits=v[1].imm.value.u;
    unsigned mask=0;
    for (unsigned i=0;i<8;++i)
        if ((bits>>(8*i))&255u) mask|=1u<<i;
    return mask;
}

// The generic input walk is intentionally concerned with many other
// properties (returns, helpers, alias escape and typing). This smaller
// projection needs only a witness of the original bytes reaching a
// machine read. An address computation alone cannot be that witness.
// Sixteen incoming dwords, four in each possible Win64 vector
// argument. Preserve their exact source coordinates across copies,
// masks, shuffles and register changes. A MOVAPS alone supplies no
// evidence that the upper elements are part of the parameter.
struct VectorOrigins {
    using Row=std::array<std::uint16_t,4>;
    std::array<Row,16> regs{};
    bool operator==(const VectorOrigins &) const = default;

    void start() {
        for (unsigned i=0;i<4;++i)
            for (unsigned k=0;k<4;++k)
                regs[i][k]=static_cast<std::uint16_t>(1u<<(4*i+k));
    }
    void join(const VectorOrigins &other) {
        for (unsigned i=0;i<regs.size();++i)
            for (unsigned k=0;k<4;++k) regs[i][k]|=other.regs[i][k];
    }
    void call() {
        std::fill_n(regs.begin(),6,Row{});
    }

    static unsigned read(const Row &r,unsigned mask) {
        unsigned lanes=0;
        for (auto k=mask&15;k;k&=k-1) lanes|=r[std::countr_zero(k)];
        return lanes;
    }
    static void use(WinEntryReads &out,unsigned sources,unsigned precision) {
        for (unsigned i=0;sources;++i,sources>>=4) {
            const auto lanes=static_cast<Byte>(sources&15);
            out.consumed[i]|=lanes;
            if ((precision==32 && lanes==1) || (precision==64 && lanes==3))
                out.numeric[i]|=static_cast<Byte>(precision/32);
        }
    }

    void step(WinEntryReads &out,const Ins &ins,const Operand *v) {
        const auto n=ins.operand_count_visible;
        if (!n) return;
        const auto dst=v[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            (v[0].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) ? xmm_id(v[0].reg.value) : -1;
        const bool write=dst>=0 && dst<16;
        bool active=false;
        for (unsigned i=0;i<n;++i) {
            if (v[i].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                !(v[i].actions&ZYDIS_OPERAND_ACTION_MASK_READ)) continue;
            const auto x=xmm_id(v[i].reg.value);
            if (x>=0 && x<16 && read(regs[x],15)) {active=true;break;}
        }
        if (!active) {
            if (write) {
                // A legacy scalar write can leave the upper lanes
                // intact even when the destination is write-only.
                auto &old=regs[dst];
                if (read(old,15)) {
                    const auto effect=xmm_write(ins,v,15);
                    if (effect.known && !effect.masked) {
                        for (unsigned k=0;k<4;++k)
                            if (effect.affected&(1u<<k)) old[k]=0;
                    } else {
                        use(out,read(old,15),0);
                        old={};
                    }
                }
            }
            return;
        }
        const auto precision=xmm_numeric_source_bits(ins);
        const auto all=write ? xmm_write(ins,v,15) : XmmWrite{};
        if (!write || !all.known || all.masked || ins.avx.vector_length>128) {
            for (unsigned i=0;i<n;++i) {
                const auto &a=v[i];
                if (a.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(a.actions&ZYDIS_OPERAND_ACTION_MASK_READ)) continue;
                const auto x=xmm_id(a.reg.value);
                if (x<0 || x>=16) continue;
                const auto mask=write ? 15u : xmm_use_lanes(ins,v,x);
                use(out,read(regs[x],mask),write ? 0 : precision);
            }
            if (write) regs[dst]={};
            return;
        }
        const auto m=ins.mnemonic;
        const bool copy=m==ZYDIS_MNEMONIC_MOVSS || m==ZYDIS_MNEMONIC_VMOVSS ||
            m==ZYDIS_MNEMONIC_MOVSD || m==ZYDIS_MNEMONIC_VMOVSD ||
            xmm_lane_transfer(ins,v,0,0).has_value();
        const auto result=xmm_scalar_result_bits(ins);
        Row row=regs[dst];
        unsigned consumed=0;
        for (unsigned lane=0;lane<4;++lane) {
            const auto bit=1u<<lane;
            if (!(all.affected&bit)) continue;
            const auto one=xmm_write(ins,v,bit);
            unsigned inputs=0;
            for (unsigned i=0;i<n;++i) {
                if (!one.inputs[i] || v[i].type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
                const auto x=xmm_id(v[i].reg.value);
                if (x>=0 && x<16) inputs|=read(regs[x],one.inputs[i]);
            }
            // VEX scalar forms copy the unused upper lanes from
            // a different operand, without computing on those lanes.
            if (copy || (result && lane>=result/32)) row[lane]=static_cast<std::uint16_t>(inputs);
            else {
                consumed|=inputs;
                row[lane]=0;
            }
        }
        use(out,consumed,precision);
        regs[dst]=row;
    }
};

struct Entry {
    EntryReads::Live live;
    VectorOrigins lanes;
    WinStackWidths bytes{};
    std::array<Copies,16> copies{};
    std::array<int,16> relative{};
    // These bits mean the entry bytes have been killed on every
    // predecessor, not that we still know the stored values. Escapes
    // and clobbers cannot resurrect an incoming home-space read.
    U32 home=0;
    std::array<Copies,4> saved{};
    std::array<Byte,4> saved_alias{};
    void invalidate_saves() {
        saved={};
        saved_alias={};
    }
    int scratch=none;
    Byte scratch_live=0;
    U32 allocation=0; // valid only for the SUB just after a checked probe
    unsigned scalar=0; // definitely narrow or independent of a result pointer
    std::array<Byte,16> result_alias{};
    Byte modified=0,prior_contents=0;
    bool escaped=false,before_self=true;
    bool operator==(const Entry &) const = default;

    void join(const Entry &other) {
        live.merge(other.live);
        lanes.join(other.lanes);
        for (unsigned i=0;i<bytes.size();++i) bytes[i]|=other.bytes[i];
        for (unsigned i=0;i<relative.size();++i)
            if (relative[i]!=other.relative[i]) relative[i]=unknown;
        for (unsigned i=0;i<result_alias.size();++i) {
            result_alias[i]&=other.result_alias[i];
            copies[i].join(other.copies[i]);
        }
        modified&=other.modified;
        prior_contents|=other.prior_contents;
        home&=other.home;
        for (unsigned i=0;i<saved.size();++i) {
            saved[i].join(other.saved[i]);
            saved_alias[i]&=other.saved_alias[i];
        }
        if (scratch!=other.scratch && other.scratch_live)
            scratch=scratch_live ? unknown : other.scratch;
        scratch_live|=other.scratch_live;
        if (allocation!=other.allocation) allocation=0;
        scalar&=other.scalar;
        escaped|=other.escaped;
        before_self|=other.before_self;
    }
    int address(const Ins &ins,const Operand &v) const {
        const auto &m=v.mem;
        if (m.segment==ZYDIS_REGISTER_FS || m.segment==ZYDIS_REGISTER_GS) return none;
        const auto id=gpr_number(m.base);
        const auto index=gpr_number(m.index);
        if (index>=0 && relative[index]!=none) {
            if (m.base==ZYDIS_REGISTER_NONE && m.scale==1 && ins.address_width==64)
                return plus(relative[index],m.disp.value);
            return unknown;
        }
        if (id<0 || relative[id]==none) return none;
        if (m.index!=ZYDIS_REGISTER_NONE || ins.address_width!=64) return unknown;
        return plus(relative[id],m.disp.value);
    }
    Byte through() const {
        unsigned pending=0;
        for (unsigned i=0;i<4;++i) {
            for (auto origin:copies[EntryReads::win[i]].source) pending|=origin>>16;
            for (auto origin:lanes.regs[i]) {
                for (unsigned j=0;origin;++j,origin>>=4)
                    if (origin&15) pending|=16u<<j;
            }
        }
        return static_cast<Byte>(pending);
    }
    void call() {
        constexpr unsigned clobber=7u|(15u<<8);
        for (auto m=clobber;m;m&=m-1) {
            const auto i=std::countr_zero(m);
            if (i!=0 && i!=10 && i!=11 && (relative[i]==unknown || relative[i]>=8))
                escaped=true;
            relative[i]=none;
            result_alias[i]=0;
            copies[i]={};
        }
        if (escaped || relative[4]>-40 || relative[4]==unknown) {
            bytes={};
            invalidate_saves();
        }
        live={};
        lanes.call();
        scalar&=~clobber;
    }
};

std::optional<U32> audit_end(const Image &image,U32 target) {
    const auto piece=image.runtime_piece(target);
    if (!piece || !piece->win64_unwind || piece->entry!=target || piece->begin!=target ||
        piece->end!=piece->entry_end || piece->end<=target) return {};
    // Work is charged on decoded instructions. A branch into a
    // distant epilogue need not walk all the bytes in between.
    const auto size=std::min<U32>(piece->end-target,65536);
    if (!image.readonly_section(target,size,true) || !image.contiguous_code(target,size) ||
        !image.loader_unchanged(target,size)) return {};
    return target+size;
}

// Temporary below the return address. Keep this out of ordinary
// CFG joins: on a known path each byte read corresponds to a
// particular surviving write. Partial overwrites drop the copy.
struct PrivateCopies {
    struct Spill {
        int start=0,end=0;
        Copies bytes;
    };
    std::array<Spill,12> slots{};
    void visit(WinEntryReads &out,const Entry &s,const Ins &ins,const Operand *ops,unsigned op,int pos) {
        const auto &v=ops[op];
        if (pos>=0 || pos==unknown || pos==none || !v.size || (v.size&7)) return;
        const auto end=pos+int(v.size/8);
        if (end>0) return;
        const bool write=v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE;
        const bool load=(v.actions&ZYDIS_OPERAND_ACTION_READ) && (op || !fixed_memory_assignment(ins,ops));
        Spill *open=nullptr;
        for (auto &slot:slots) {
            if (slot.start<slot.end && pos<slot.end && end>slot.start) {
                if (load && pos>=slot.start && end<=slot.end) {
                    const auto bytes=(1u<<unsigned(end-slot.start))-(1u<<unsigned(pos-slot.start));
                    slot.bytes.consume(out,bytes);
                }
                if (write) slot={};
            }
            if (!open && slot.start==slot.end) open=&slot;
        }
        if (!open || op || v.size>64 || v.actions!=ZYDIS_OPERAND_ACTION_WRITE ||
            ins.mnemonic!=ZYDIS_MNEMONIC_MOV || ins.operand_count_visible!=2 ||
            ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || fixed_width::byte_shift(ops[1].reg.value)) return;
        const auto from=gpr_number(ops[1].reg.value);
        if (from>=0) *open={pos,end,s.copies[from]};
    }
};

struct Audit {
    const Image &image;
    U32 first,end;
    unsigned &work;
    const FunctionCode *owner=nullptr;
    WinEntryReads reads{};
    EntryReads registers{false};
    std::map<U32,Entry> entries;
    std::vector<U32> pending;
    std::vector<Byte> boundaries;
    WinCallPath *path=nullptr;
    PrivateCopies *private_copies=nullptr;
    std::shared_ptr<WinReadLinks> links;
    std::map<U32,SwitchTable> tables;
    std::optional<WinEntryReads> prefix;
    std::map<U32,Entry> deferred;

    void forward(const Entry &s,const Ins &ins,U32 next,unsigned depth) {
        const auto pending=s.through();
        if (!pending) return;
        reads.through|=pending;
        const auto address=std::int64_t(next)+ins.raw.imm[0].value.s;
        if (owner || depth || !ins.raw.imm[0].is_relative || address<=0 || address>UINT32_MAX ||
            (address>=first && address<end) || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
            s.relative[4]>-40 || s.relative[4]==unknown || s.escaped) {
            reads.untraced|=pending;
            return;
        }
        if (!links) links=std::make_shared<WinReadLinks>();
        auto &edges=links->edges;
        const auto target=static_cast<U32>(address);
        auto it=std::ranges::find(edges,target,&WinReadLinks::Edge::target);
        if (it==edges.end()) {
            if (edges.size()>=6) {
                reads.untraced|=pending;
                return;
            }
            edges.push_back({target});
            it=edges.end()-1;
        }
        it->possible|=pending;
        for (unsigned i=0;i<4;++i) {
            const auto &row=s.copies[EntryReads::win[i]].source;
            for (unsigned k=0;k<4;++k) {
                for (auto m=row[k]>>16;m;m&=m-1)
                    it->integer[i][std::countr_zero(m)]|=Copies::lane[k];
                it->vector[i][k]|=s.lanes.regs[i][k];
            }
        }
    }

    bool schedule(U32 pc,const Entry &s) {
        if (pc<first || pc>=end) {
            reads.complete=false;
            return true;
        }
        const auto [it,inserted]=entries.try_emplace(pc,s);
        if (!inserted) {
            auto next=it->second;
            next.join(s);
            if (next==it->second) return true;
            if (next.relative[4]==unknown) reads.complete=false;
            it->second=next;
        }
        if (entries.size()>512 || pending.size()>=1536) return false;
        pending.push_back(pc);
        return true;
    }

    // Copying a register does not itself make its upper bits live.
    // Process reads before kills (including when source and dest are
    // the same). A conditional write cannot discard a live old lane.
    void consume(Entry &s,const Ins &ins,const Operand *v) {
        const auto m=ins.mnemonic;
        const bool pair=ins.operand_count_visible==2 && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            v[1].type==ZYDIS_OPERAND_TYPE_REGISTER;
        const bool zero=pair && (m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) &&
            v[0].reg.value==v[1].reg.value;
        const int dest=pair && m==ZYDIS_MNEMONIC_MOV && v[0].size>=32 ? gpr_number(v[0].reg.value) : -1;
        const int source=dest>=0 ? gpr_number(v[1].reg.value) : -1;
        Copies moved;
        if (source>=0) {
            moved=s.copies[source];
            if (v[0].size==32) moved.kill(240);
        }
        for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &a=v[i];
            if (a.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                for (const auto reg:{a.mem.base,a.mem.index})
                    if (const auto id=gpr_number(reg);id>=0)
                        s.copies[id].consume(reads,EntryReads::bytes(reg,ins.address_width));
            } else if (a.type==ZYDIS_OPERAND_TYPE_REGISTER && (a.actions&ZYDIS_OPERAND_ACTION_MASK_READ) &&
                !zero && !(i==1 && source>=0)) {
                const auto id=gpr_number(a.reg.value);
                if (id>=0) {
                    auto mask=EntryReads::bytes(a.reg.value,a.size);
                    if (!i && a.size>=16) mask&=tested_bytes(ins,v);
                    const bool spill=i==1 && m==ZYDIS_MNEMONIC_MOV &&
                        v[0].type==ZYDIS_OPERAND_TYPE_MEMORY && s.address(ins,v[0])!=none;
                    s.copies[id].consume(reads,mask,!spill);
                }
            }
        }
        for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &a=v[i];
            if (a.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(a.actions&ZYDIS_OPERAND_ACTION_WRITE)) continue;
            if (const auto id=gpr_number(a.reg.value);id>=0)
                s.copies[id].kill(a.size>=32 ? 255u : EntryReads::bytes(a.reg.value,a.size));
        }
        if (source>=0) s.copies[dest]=moved;
    }

    void returning(Byte outputs) {
        if (!reads.normal) reads.returned_storage=outputs;
        else reads.returned_storage&=outputs;
        reads.normal=true;
    }

    void access(Entry &s,const Ins &ins,const Operand *ops,unsigned op,int pos) {
        const auto &v=ops[op];
        const auto m=ins.mnemonic;
        const bool write=(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)!=0;
        const bool read=(v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) && (op || !fixed_memory_assignment(ins,ops));
        if (pos==none) {
            if (write && s.escaped) {
                s.invalidate_saves();
                s.bytes={};
                reads.complete=false;
            }
            return;
        }
        if (pos==unknown) reads.indexed=true;
        if (pos==unknown || !v.size || v.size%8 || m==ZYDIS_MNEMONIC_BTC ||
            m==ZYDIS_MNEMONIC_BTR || m==ZYDIS_MNEMONIC_BTS || m==ZYDIS_MNEMONIC_BT) {
            if (write) {
                s.invalidate_saves();
                s.bytes={};
            }
            if (read && s.scratch_live) reads.conflict=true;
            reads.complete=false;
            return;
        }
        if (private_copies) private_copies->visit(reads,s,ins,ops,op,pos);
        const auto last=pos+int(v.size/8);
        if (s.scratch_live && (s.scratch==unknown || (pos<s.scratch+8 && last>s.scratch))) {
            if (s.scratch==unknown) {reads.conflict=true;return;}
            const auto lo=std::max(pos-s.scratch,0),hi=std::min(last-s.scratch,8);
            const auto mask=(1u<<hi)-(1u<<lo);
            if (read && (s.scratch_live&mask)) reads.conflict=true;
            if (v.actions&ZYDIS_OPERAND_ACTION_WRITE) s.scratch_live&=static_cast<Byte>(~mask);
        }
        if (pos<8 && last>0) {
            if (write || (path && read)) reads.conflict=true;
            return;
        }
        if (last<=base_slot) {
            // The four home slots are not initial stack arguments.
            // A read before a matching write is not ordinary Win64.
            if (pos>=8) {
                const auto mask=static_cast<U32>(((std::uint64_t{1}<<(v.size/8))-1)<<(pos-8));
                if (read && (mask&~s.home)) reads.conflict=true;
                if (v.actions&ZYDIS_OPERAND_ACTION_WRITE) s.home|=mask;
                // Saving to a home slot alone cannot establish use.
                // Carry the dependency through a matching reload.
                const auto first=unsigned(pos-8)/8;
                const bool low=!(pos%8) && v.size<=64;
                const auto copy=low && op<2 && m==ZYDIS_MNEMONIC_MOV && ins.operand_count_visible==2 &&
                    ops[op^1].type==ZYDIS_OPERAND_TYPE_REGISTER ? gpr_number(ops[op^1].reg.value) : -1;
                for (auto i=first;i<4 && 8*int(i+1)<last;++i) {
                    const auto covered=(mask>>(8*i))&255u;
                    if (read && (v.actions&ZYDIS_OPERAND_ACTION_READ)) {
                        if (op==1 && copy>=0 && v.size>=32) {
                            auto moved=s.saved[i];
                            moved.kill(255u^covered);
                            s.copies[copy]=moved;
                        } else if (m!=ZYDIS_MNEMONIC_MOV || copy>=0) {
                            s.saved[i].consume(reads,covered);
                        }
                    }
                    if (!write) continue;
                    s.saved[i].kill(covered);
                    s.saved_alias[i]=0;
                    if (!op && copy>=0 && v.size>=32 && v.actions==ZYDIS_OPERAND_ACTION_WRITE) {
                        auto moved=s.copies[copy];
                        moved.kill(255u^covered);
                        s.saved[i].join(moved);
                        if (v.size==64) s.saved_alias[i]=s.result_alias[copy];
                    }
                }
            }
            return;
        }
        if (pos<base_slot || last>end_slot || (ins.attributes&ZYDIS_ATTRIB_HAS_LOCK)) {
            reads.conflict=true;
            return;
        }
        const auto i=(pos-base_slot)/8;
        if (v.size>64 || pos%8+v.size/8>8) {
            // A bulk transfer can include padding, or be a save of a
            // single vector. Only the main lane analysis may split it.
            if (write) std::fill(s.bytes.begin()+i,s.bytes.begin()+(last-base_slot+7)/8,Byte{});
            reads.complete=false;
            return;
        }
        const auto mask=static_cast<Byte>(((1u<<(v.size/8))-1)<<(pos%8));
        if (read) {
            const auto live=static_cast<Byte>(mask&s.bytes[i]);
            if (v.actions&ZYDIS_OPERAND_ACTION_READ) reads.bytes[i]|=live;
            const auto dst=m==ZYDIS_MNEMONIC_MOV && op==1 && v.size>=32 && !(pos%8) &&
                live==mask && ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER ? gpr_number(ops[0].reg.value) : -1;
            if (dst>=0) s.copies[dst].load(i,live);
            else if (!op && !(pos%8)) reads.needed[i]|=static_cast<Byte>(live&tested_bytes(ins,ops));
            else reads.needed[i]|=live;
            if (!(pos%8) && (v.size==32 || v.size==64) && (mask&s.bytes[i])==mask &&
                xmm_numeric_source_bits(ins)==v.size) reads.floating|=1u<<i;
        }
        if (write) s.bytes[i]&=static_cast<Byte>(~mask);
    }

    bool transfer(Entry &s,U32 ip,const Ins &ins,const Operand *v) {
        const auto m=ins.mnemonic;
        const auto n=ins.operand_count_visible;
        if (address_hint(ins)) return true;
        consume(s,ins,v);
        s.lanes.step(reads,ins,v);
        EntryReads::Registers used;
        if (!registers.inspect(image,{ip,UINT32_MAX,ins.length,Flow::Next},s.live,ins,v,&used)) return false;
        for (unsigned i=0;i<used.count;++i) {
            const auto &u=used.uses[i];
            if (!u.id && !u.index && m==ZYDIS_MNEMONIC_PUSH && v[0].size==64 &&
                !s.scratch_live && verified_push_allocation(image,first,end,ip+ins.length,s.relative[4])) {
                s.scratch=plus(s.relative[4],-8);
                s.scratch_live=255;
                continue;
            }
            if (u.id>=16) {
                const auto id=u.id-16;
                const auto bits=xmm_numeric_source_bits(ins);
                reads.xmm[id]|=static_cast<Byte>(u.live);
                if ((bits==32 && u.live==1) || (bits==64 && u.live==3))
                    reads.typed|=static_cast<Byte>(1u<<id);
            } else {
                const auto &bank=EntryReads::win;
                const auto at=std::ranges::find(bank,u.id);
                if (at==bank.end()) {
                    // A genuine extra input is incompatible with an
                    // ordinary Win64 positional call.
                    reads.conflict=true;
                    return false;
                }
                // Saving an incoming register to its own home does not
                // establish use of an otherwise dead parameter.
                const auto ordinal=static_cast<unsigned>(at-bank.begin());
                if (u.index==1 && m==ZYDIS_MNEMONIC_MOV && v[0].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                    s.address(ins,v[0])==8+8*int(ordinal)) continue;
                reads.gpr[ordinal]|=static_cast<Byte>(u.live);
            }
        }
        if (m==ZYDIS_MNEMONIC_PUSH || m==ZYDIS_MNEMONIC_POP) {
            if (ins.operand_width!=64 || !n || v[0].type==ZYDIS_OPERAND_TYPE_MEMORY) return false;
            if (m==ZYDIS_MNEMONIC_POP) {
                const auto id=v[0].type==ZYDIS_OPERAND_TYPE_REGISTER ? gpr_number(v[0].reg.value) : -1;
                if (id<0 || id==4) return false;
                if (s.scratch_live && s.relative[4]==s.scratch) {
                    // A POP can recycle an unused allocation. Only the
                    // discarded value in a volatile register is harmless.
                    if (!id || win64_nonvolatile_gpr(v[0].reg.value) || ip+ins.length>=end) return false;
                    const auto next=image.at(ip+ins.length,true);
                    if (next.empty() || next[0]!=0xc3) return false;
                    s.scratch_live=0;
                }
                s.scalar&=~(1u<<id);
                s.relative[id]=none;
                s.result_alias[id]=0;
            }
            s.relative[4]=plus(s.relative[4],m==ZYDIS_MNEMONIC_PUSH ? -8 : 8);
            return s.relative[4]!=unknown && s.relative[4]<=0;
        }
        for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &a=v[i];
            if (a.type!=ZYDIS_OPERAND_TYPE_MEMORY || m==ZYDIS_MNEMONIC_LEA) continue;
            const auto exact=path ? path->position(i) : std::nullopt;
            access(s,ins,v,i,exact ? *exact : s.address(ins,a));
            const int base=gpr_number(a.mem.base);
            if (base>=0) {
                const auto alias=s.result_alias[base];
                if ((a.actions&ZYDIS_OPERAND_ACTION_MASK_READ) && (i || !fixed_memory_assignment(ins,v)))
                    s.prior_contents|=static_cast<Byte>(alias&~s.modified);
                if (a.actions&ZYDIS_OPERAND_ACTION_WRITE) s.modified|=alias;
            }
            if (!i && n>=2 && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].size==64 &&
                (a.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) {
                const auto id=gpr_number(v[1].reg.value);
                if (id>=0 && (s.relative[id]==unknown || s.relative[id]>=8)) s.escaped=true;
            }
        }
        int dest=none;
        Byte result=0;
        bool independent=false;
        if (n>=2 && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && v[0].size==64) {
            const auto index=gpr_number(v[0].reg.value);
            if (m==ZYDIS_MNEMONIC_MOV && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER) {
                if (const auto id=gpr_number(v[1].reg.value);id>=0) {
                    dest=s.relative[id];
                    result=s.result_alias[id];
                    independent=(s.scalar&(1u<<id))!=0;
                }
            } else if (m==ZYDIS_MNEMONIC_MOV && v[1].type==ZYDIS_OPERAND_TYPE_MEMORY) {
                const auto pos=s.address(ins,v[1]);
                if (pos>=8 && pos<base_slot && !(pos%8)) result=s.saved_alias[(pos-8)/8];
            } else if (m==ZYDIS_MNEMONIC_LEA && v[1].type==ZYDIS_OPERAND_TYPE_MEMORY) {
                dest=s.address(ins,v[1]);
                independent=v[1].mem.base==ZYDIS_REGISTER_RIP;
                const auto base=gpr_number(v[1].mem.base);
                if (base>=0 && v[1].mem.index==ZYDIS_REGISTER_NONE &&
                    !v[1].mem.disp.value && ins.address_width==64)
                    result=s.result_alias[base];
            } else if (index==4 && s.allocation && m==ZYDIS_MNEMONIC_SUB &&
                       v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].reg.value==ZYDIS_REGISTER_RAX)
                dest=plus(s.relative[4],-int(s.allocation));
            else if (index>=0 && (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) &&
                     v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && v[1].imm.value.s>=-span &&
                     v[1].imm.value.s<=span)
                dest=plus(s.relative[index],(m==ZYDIS_MNEMONIC_ADD ? 1 : -1)*v[1].imm.value.s);
            else if (index>=0 && (v[0].actions&ZYDIS_OPERAND_ACTION_MASK_READ) && s.relative[index]!=none)
                dest=unknown;
        }
        for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &a=v[i];
            if (a.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(a.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            const auto id=gpr_number(a.reg.value);
            if (id<0) continue;
            int value=i ? none : dest;
            const bool conditional=(a.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)!=0;
            if ((conditional || a.size<32) && s.relative[id]!=value) value=unknown;
            if (path && id!=4) {
                if (const auto position=path->relative(id)) value=*position;
            }
            s.relative[id]=value;
            auto &alias=s.result_alias[id];
            alias=!i && !conditional && a.size==64 ? result : 0;
            if (id==4 && (value==unknown || value==none || value>0)) return false;
            // SETcc alone leaves the upper bytes of a pointer intact.
            // Whole-register copies can, however, relay a zero-extended
            // scalar across both a join and a preserving register.
            const auto mask=1u<<id;
            if (!i && !conditional && (a.size==32 || independent ||
                m==ZYDIS_MNEMONIC_MOVZX || direct_gpr_literal(ins,v)==0)) s.scalar|=mask;
            else if (a.size>=32) s.scalar&=~mask;
        }
        s.allocation=0;
        reads.escaped|=s.escaped;
        return !reads.conflict;
    }

    void follow(Entry s,std::int64_t target,unsigned depth) {
        // A direct tail transfer has no pushed return address. Carry
        // surviving entry bytes, not the other function's prototype.
        if (!work || depth>=2 || s.relative[4] || s.escaped || target<=0 || target>UINT32_MAX ||
            image.vectorcall_entry(static_cast<U32>(target))) {
            reads.complete=false;
            return;
        }
        const auto pc=static_cast<U32>(target);
        const auto last=audit_end(image,pc);
        if (!last || (pc<end && *last>first)) {
            reads.complete=false;
            return;
        }
        Audit child{image,pc,*last,work};
        child.walk(s,depth+1);
        const auto &more=child.reads;
        reads.complete&=more.complete;
        reads.conflict|=more.conflict;
        if (more.normal) returning(more.returned_storage);
        reads.scalar_result|=more.scalar_result;
        reads.through|=more.through;
        reads.untraced|=more.through;
        reads.return_lanes|=more.return_lanes;
        reads.prior_contents|=more.prior_contents;
        reads.modified|=more.modified;
        reads.self_call|=more.self_call;
        reads.escaped|=more.escaped;
        reads.typed|=more.typed;
        reads.floating|=more.floating;
        for (unsigned i=0;i<reads.gpr.size();++i) {
            reads.gpr[i]|=more.gpr[i];
            reads.demanded[i]|=more.demanded[i];
            reads.xmm[i]|=more.xmm[i];
            reads.numeric[i]|=more.numeric[i];
            reads.consumed[i]|=more.consumed[i];
        }
        for (unsigned i=0;i<reads.bytes.size();++i) {
            reads.bytes[i]|=more.bytes[i];
            reads.needed[i]|=more.needed[i];
        }
    }

    bool prologue_probe(Entry &s,U32 ip,const Ins &ins) const {
        if (ip-first>=255 || ins.length!=5 || !ins.raw.imm[0].is_relative ||
            ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_width!=64) return false;
        const auto next=ip+ins.length;
        const auto dest=std::int64_t(next)+ins.raw.imm[0].value.s;
        if (dest<=0 || dest>UINT32_MAX || (dest>=first && dest<end)) return false;
        const auto seq=image.at(next,true);
        if (seq.size()<3 || seq[0]!=0x48 || (seq[1]!=0x29 && seq[1]!=0x2b) ||
            seq[2]!=(seq[1]==0x29 ? 0xc4 : 0xe0)) return false;
        const auto frame=image.fixed_stack_allocation(ip,true);
        if (!frame || frame->begin!=first || frame->end!=end || frame->body<next+3 ||
            frame->bytes>span || !verified_probe_body(image,static_cast<U32>(dest))) return false;
        s.allocation=frame->bytes;
        return true;
    }

    // A recursive caller already has a checked graph. Reuse the
    // destinations, but never take its current call annotation as
    // evidence of an input. A conditional table is not a closed set.
    bool dispatch(U32 ip,const Entry &s,unsigned depth) {
        auto note=[&](U32 target) {return target>=first && target<end && schedule(target,s);};
        if (!owner) {
            if (depth || path) return false;
            auto it=tables.find(ip);
            if (it==tables.end()) {
                if (tables.size()>=4 || !work) return false;
                const auto previous=[&](U32 at) {
                    for (unsigned n=1;n<=std::min(15u,at-first);++n) {
                        const auto length=boundaries[at-first-n];
                        if (length==n) return n;
                        if (length!=255) break;
                    }
                    return 0u;
                };
                auto table=switch_at(image,ip,first,end,previous,SwitchView::Inputs,&tables);
                if (!table || !input_switch_local(*table,first,end,false) ||
                    table->distinct_targets>work) return false;
                it=tables.emplace(ip,std::move(*table)).first;
            }
            if (!prefix) {
                const auto [row,inserted]=deferred.try_emplace(ip,s);
                if (!inserted) row->second.join(s);
                return true;
            }
            bool ok=true;
            it->second.each_transfer([&](U32 target,unsigned) {
                if (ok) ok=note(target);
            });
            return ok;
        }
        if (auto it=owner->switches.find(ip);it!=owner->switches.end()) {
            const auto &table=it->second;
            if (table.possible() || table.roots_only || !table.other_local.empty()) return false;
            bool ok=true,any=false;
            table.each_transfer([&](U32 target,unsigned) {
                any=true;
                if (ok) ok=note(target);
            });
            return any && ok;
        }
        if (auto it=owner->jumps.find(ip);it!=owner->jumps.end())
            return !it->second.empty() && std::ranges::all_of(it->second,note);
        return false;
    }

    // First reach a fixed point on all ordinary successors. This
    // preserves independent default exits even when a large table
    // would otherwise exhaust the work before they are inspected.
    bool begin_tables() {
        if (deferred.empty() || prefix || !reads.complete || !work) return false;
        prefix=reads;
        if (links) prefix->links=std::make_shared<const WinReadLinks>(*links);
        const auto before=pending.size();
        for (const auto &[pc,s]:deferred) {
            if (!dispatch(pc,s,0)) {
                reads.complete=false;
                return false;
            }
        }
        return pending.size()>before;
    }

    // A predecessor bypassing the selector proof invalidates only
    // table-dependent observations, including their forwarding links.
    void check_tables() {
        if (!prefix) return;
        for (const auto &[pc,state]:entries) note_switch_entry(tables,pc);
        if (reads.complete && close_input_switches(image,tables,first,false)) return;
        const auto conflict=reads.conflict;
        reads=*prefix;
        reads.complete=false;
        reads.conflict|=conflict;
        links.reset();
    }

    void walk(const Entry &start,unsigned depth=0) {
        boundaries.resize(end-first);
        reads.complete=true;
        schedule(first,start);
        for (unsigned k=0;k<pending.size() || begin_tables();++k) {
            auto ip=pending[k];
            Entry s=entries.find(ip)->second;
            for (;;) {
                if (ip>=end || !work) {
                    reads.complete=false;
                    break;
                }
                --work;
                Ins ins;
                Operand v[ZYDIS_MAX_OPERAND_COUNT];
                if (!intel_decoder().read_data(image.at(ip,true),ins,v) ||
                    !ins.length || ins.meta.branch_type==ZYDIS_BRANCH_TYPE_FAR) {
                    reads.conflict=true;
                    return;
                }
                if (ins.length>end-ip) {
                    // Reaching the work window is an incomplete scan.
                    // Only crossing the real function end is a conflict.
                    const auto owner=image.runtime_piece(first);
                    reads.complete=false;
                    if (!owner || owner->end<=end) reads.conflict=true;
                    break;
                }
                auto &seen=boundaries[ip-first];
                if (seen && seen!=ins.length) {
                    reads.conflict=true;
                    return;
                }
                if (!seen) {
                    seen=ins.length;
                    for (unsigned j=1;j<ins.length;++j) {
                        auto &byte=boundaries[ip-first+j];
                        if (byte && byte!=255) {
                            reads.conflict=true;
                            return;
                        }
                        byte=255;
                    }
                }
                const auto next=ip+ins.length;
                const auto kind=ins.meta.category;
                if (kind==ZYDIS_CATEGORY_RET) {
                    if (s.relative[4]!=0 || ins.mnemonic!=ZYDIS_MNEMONIC_RET ||
                        ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_count_visible) {
                        reads.conflict=true;
                        return;
                    }
                    s.copies[0].consume(reads,255);
                    reads.return_lanes|=static_cast<std::uint16_t>(VectorOrigins::read(s.lanes.regs[0],15));
                    reads.independent_return|=s.before_self;
                    reads.prior_contents|=s.prior_contents;
                    reads.modified|=s.modified;
                    returning(static_cast<Byte>(s.result_alias[0]&s.modified&~s.prior_contents));
                    reads.scalar_result|=(s.scalar&1u)!=0;
                    break;
                }
                if (path) {
                    // No concrete execution or external memory reads.
                    // Only take a branch if the tracked facts prove its
                    // outcome. A call invalidates this specialization.
                    if (kind==ZYDIS_CATEGORY_CALL) {reads.complete=false;return;}
                    path->step(ins,v,s.relative[4]);
                }
                if (kind==ZYDIS_CATEGORY_CALL) {
                    if (ins.raw.imm[0].is_relative && !ins.raw.imm[0].value.s) {
                        reads.conflict=true;
                        return;
                    }
                    if (ins.raw.imm[0].is_relative && std::int64_t(next)+ins.raw.imm[0].value.s==first) {
                        s.before_self=false;
                        reads.self_call=true;
                    }
                    if (prologue_probe(s,ip,ins)) {
                        // The size in RAX and the argument bank survive
                        // this helper. Decode the checked SUB normally.
                        ip=next;
                        if (entries.contains(ip)) {
                            if (!schedule(ip,s)) {reads.complete=false;return;}
                            break;
                        }
                        continue;
                    }
                    // An indirect memory target is itself an address
                    // read. Its home slot must not be mistaken for an
                    // otherwise narrow argument or go unnoticed.
                    if (ins.operand_count_visible && v[0].type==ZYDIS_OPERAND_TYPE_MEMORY)
                        access(s,ins,v,0,s.address(ins,v[0]));
                    forward(s,ins,next,depth);
                    for (auto id:EntryReads::win) s.copies[id].consume(reads,255,false);
                    consume(s,ins,v);
                    s.call();
                    reads.escaped|=s.escaped;
                } else if (kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR) {
                    consume(s,ins,v);
                    if (path) {
                        const auto take=kind==ZYDIS_CATEGORY_COND_BR ? path->branch(ins) : std::optional{true};
                        const auto target=std::int64_t(next)+ins.raw.imm[0].value.s;
                        if (!take || !ins.raw.imm[0].is_relative || ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN ||
                            (*take && (target<first || target>=end))) {
                            reads.complete=false;
                            return;
                        }
                        ip=*take ? static_cast<U32>(target) : next;
                        continue;
                    }
                    if (!ins.raw.imm[0].is_relative || ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN) {
                        if (kind==ZYDIS_CATEGORY_UNCOND_BR && dispatch(ip,s,depth)) break;
                        reads.complete=false;
                        break;
                    }
                    const auto target=std::int64_t(next)+ins.raw.imm[0].value.s;
                    if (target<first || target>=end) follow(s,target,depth);
                    else if (!schedule(static_cast<U32>(target),s)) {
                        reads.complete=false;
                        return;
                    }
                    if (kind==ZYDIS_CATEGORY_UNCOND_BR) break;
                } else if (terminal_instruction(ins,image.pe.subsystem) || !transfer(s,ip,ins,v)) {
                    reads.complete=false;
                    break;
                }
                ip=next;
                if (entries.contains(ip)) {
                    if (!schedule(ip,s)) {
                        reads.complete=false;
                        return;
                    }
                    break;
                }
            }
            if (reads.conflict || !work) {
                reads.complete=false;
                return;
            }
        }
    }
};
} // namespace

static void consumed_lanes(WinEntryReads &out) {
    for (unsigned i=0;i<4;++i) {
        if (!out.consumed[i]) continue;
        // An upper lane or a second, incompatible numeric use is a
        // real conflict. Never infer float from an arbitrary shuffle.
        const auto bytes=out.consumed[i];
        out.xmm[i]=bytes;
        const auto bit=static_cast<Byte>(1u<<i);
        if ((bytes==1 && out.numeric[i]==1) || (bytes==3 && out.numeric[i]==2))
            out.typed|=bit;
        else out.typed&=static_cast<Byte>(~bit);
    }
}

static WinEntryReads inspect_reads(const Image &image,U32 target,unsigned &work,
                                   const FunctionCode *owner,WinCallPath *path,PrivateCopies *copies) {
    if (!work) return {};
    const auto end=audit_end(image,target);
    if (!end) return {};
    auto steps=std::min(work,win64_read_limit);
    const auto allowance=steps;
    if (owner && (owner->ops.empty() || owner->ops.begin()->first!=target || owner->bound!=*end ||
        owner->windowed || owner->fragment || owner->overlap || owner->inferred ||
        !owner->partial.empty() || owner->resume_rva || owner->switch_limited)) return {};
    Audit audit{image,target,*end,steps,owner};
    audit.path=path;
    audit.private_copies=copies;
    Entry start;
    start.live=audit.registers.initial();
    start.lanes.start();
    start.live[0]=start.live[10]=start.live[11]=255;
    start.relative.fill(none);
    start.relative[4]=0;
    for (unsigned i=0;i<4;++i) start.copies[EntryReads::win[i]].load(16+i,255);
    start.result_alias[1]=1;
    start.result_alias[2]=2;
    start.bytes.fill(255);
    audit.walk(start);
    audit.check_tables();
    auto &out=audit.reads;
    if (audit.links) out.links=std::move(audit.links);
    consumed_lanes(out);
    work-=allowance-steps;
    return audit.reads;
}

WinEntryReads win64_stack_reads(const Image &image,U32 target,unsigned &work,const FunctionCode *owner) {
    return inspect_reads(image,target,work,owner,nullptr,nullptr);
}

void win64_forwarded_reads(const Image &image,WinEntryReads &out,unsigned &work) {
    if (!out.links || !out.through || out.self_call || out.escaped || out.conflict ||
        out.returned_storage || std::ranges::any_of(out.bytes,[](Byte v){return v!=0;})) return;
    Byte pending=out.untraced;
    for (const auto &edge:out.links->edges) {
        // A short prefix can prove consumption. Only a complete,
        // ordinary return can rule out forwarding. This read never
        // asks for the transitive summary of the same target.
        if (work<win64_helper_limit || image.vectorcall_entry(edge.target)) {
            pending|=edge.possible;
            continue;
        }
        unsigned budget=win64_helper_limit;
        const auto child=cached_stack_reads(image,edge.target,budget);
        work-=win64_helper_limit-budget;
        if (child.conflict || child.self_call || child.returned_storage) {
            pending|=edge.possible;
            continue;
        }
        const auto closed=child.complete && child.normal && !child.escaped && !child.indexed;
        for (unsigned i=0;i<4;++i) {
            const auto from=child.demanded[i];
            const auto mask=child.consumed[i];
            const auto bit=1u<<i;
            const bool gpr=!closed || (child.through&bit) || child.gpr[i] || from;
            const bool xmm=!closed || (child.through&(bit<<4)) || child.xmm[i] || mask ||
                           (child.return_lanes&(15u<<(4*i)));
            for (unsigned j=0;j<4;++j) {
                const auto origin=edge.integer[i][j];
                if (!origin) continue;
                if (gpr) pending|=static_cast<Byte>(1u<<j);
                out.demanded[j]|=static_cast<Byte>(from&origin);
                if (closed && (from&origin)) out.downstream|=static_cast<Byte>(1u<<j);
            }
            const auto &v=edge.vector[i];
            if (xmm) {
                auto origins=VectorOrigins::read(v,15);
                for (unsigned j=0;origins;++j,origins>>=4)
                    if (origins&15) pending|=static_cast<Byte>(16u<<j);
            }
            if (mask) {
                const auto width=(child.typed&bit) ? 32u*std::popcount(unsigned(mask)) : 0u;
                // A scalar double needs both adjacent original lanes,
                // in order. A shuffle may only carry raw bytes.
                const auto sources=VectorOrigins::read(v,mask);
                const bool ordered=mask==1 || (mask==3 && !(v[0]&0xeeeeu) && 2u*v[0]==v[1]);
                VectorOrigins::use(out,sources,ordered ? width : 0u);
                if (ordered && width && closed)
                    for (unsigned j=0,remaining=sources;remaining;++j,remaining>>=4)
                        if (remaining&15) out.downstream|=static_cast<Byte>(16u<<j);
            }
        }
    }
    out.through=pending;
    consumed_lanes(out);
}

WinEntryReads win64_path_reads(const Image &image,U32 target,unsigned &work,const WinPathInputs &inputs) {
    if (!work || !inputs.mask) return {};
    auto steps=std::min(work,384u);
    const auto allowance=steps;
    WinCallPath path(inputs);
    PrivateCopies copies;
    const auto result=inspect_reads(image,target,steps,nullptr,&path,&copies);
    work-=allowance-steps;
    if (result.indexed || !result.complete || !result.normal || result.escaped || result.conflict) return {};
    return result;
}
} // namespace dfa::native
