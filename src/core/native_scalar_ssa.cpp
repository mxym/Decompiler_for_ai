#include "native_scalar_operands.hpp"
#include "native_scalar_schedule.hpp"
#include "native_function_cfg.hpp"
#include "native_dominance.hpp"
#include "native_scalar_coverage.hpp"
#include "native_abi.hpp"
#include "native_micro_ir.hpp"
#include "native_call.hpp"
#include "native_callsite.hpp"
#include "native_project.hpp"
#include "native_quotient.hpp"
#include "native_guard_range.hpp"
#include "native_integer.hpp"
#include "native_use.hpp"
#include "native_value_bits.hpp"
#include "native_xref_decode.hpp"
#include <bit>
#include <algorithm>
#include <array>
#include <functional>
#include <limits>
#include <set>
#include <utility>

namespace dfa::native {
namespace {
using Id=unsigned;
using U32=std::uint32_t;
using Mask=std::uint64_t;
using Mn=ZydisMnemonic;
using Reg=ZydisRegister;
using Operand=ZydisDecodedOperand;
using It=ScalarFrame::Iterator;

constexpr Mask bit(unsigned i) { return Mask{1}<<i; }
constexpr unsigned none=UINT32_MAX;
constexpr unsigned reg_count=16, discarded=none-1;
constexpr Mask mask(unsigned width) { return fixed_width::low(width); }
unsigned reg_id(Reg r) {
    if (r>=ZYDIS_REGISTER_AH && r<=ZYDIS_REGISTER_BH) return none;
    const auto id=gpr_number(r);
    return id<0 ? none : static_cast<unsigned>(id);
}
constexpr auto win_args=win64_abi.gprs;
constexpr std::string_view sysv_entry[]={
    "entry.rdi","entry.rsi","entry.rdx","entry.rcx","entry.r8","entry.r9"};
static_assert(std::size(sysv_entry)==sysv64_abi.gprs.size());

struct ScalarRegion {
    It first,last;
    unsigned next=none,taken=none;
    Mask reads=0,writes=0,wide=0;
    std::vector<unsigned> slot_reads,slot_writes;
    unsigned latch=none,exit=none,escape=none,join=none,only_pred=none;
    std::vector<unsigned> loop;
    bool observes=false,required=false;
    bool reaches(unsigned i) const { return next==i || taken==i; }
    bool same_edges(const ScalarRegion &b) const {
        return (next==b.next && taken==b.taken) || (next==b.taken && taken==b.next);
    }
    void each(const auto &visit) const {
        if (next!=none) visit(next);
        if (taken!=none && taken!=next) visit(taken);
    }
    bool split() const { return taken!=none && next!=none; }
};

// All exits must restore the same frame. Compare entire instructions,
// rejecting incoming edges in the middle of any epilogue copy.
struct ScalarPlan {
    std::vector<ScalarRegion> blocks;
    std::optional<Dominators> dominance;
    unsigned exit=0;

    bool multi_exit=false,cyclic=false;
    // Two arms can end in copies of the same loop comparison, with
    // opposite fallthroughs. Join the states BEFORE that comparison.
    // Restrict this to byte-identical register/immediate tests. Reads,
    // different successors and flags inherited from an arm stay separate.
    static bool opposite(Mn a,Mn b) {
        switch (a) {
        case ZYDIS_MNEMONIC_JZ:return b==ZYDIS_MNEMONIC_JNZ;
        case ZYDIS_MNEMONIC_JB:return b==ZYDIS_MNEMONIC_JNB;
        case ZYDIS_MNEMONIC_JBE:return b==ZYDIS_MNEMONIC_JNBE;
        case ZYDIS_MNEMONIC_JL:return b==ZYDIS_MNEMONIC_JNL;
        case ZYDIS_MNEMONIC_JLE:return b==ZYDIS_MNEMONIC_JNLE;
        default:return false;
        }
    }
    static std::optional<It> tail_test(const ScalarRegion &b) {
        if (!b.split() || b.first==b.last || b.first==std::prev(b.last)) return {};
        const auto it=std::prev(b.last,2);
        const auto &op=it->second;
        if ((op.ins.mnemonic!=ZYDIS_MNEMONIC_CMP && op.ins.mnemonic!=ZYDIS_MNEMONIC_TEST) ||
            op.ins.operand_count_visible!=2 || op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            (op.ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER && op.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE))
            return {};
        return it;
    }
    bool factor_latches(const Image &image,std::span<const unsigned> latches) {
        if (image.project) return false;
        const auto first=latches.front();
        const auto &ref=blocks[first];
        const auto test=tail_test(ref);
        if (!test) return false;
        const auto branch=std::prev(ref.last)->second.ins.mnemonic;
        const auto length=(*test)->second.ins.length;
        const auto bytes=image.at((*test)->first,true);
        if (bytes.size()<length) return false;
        for (auto id:latches.subspan(1)) {
            const auto &b=blocks[id];
            if (!b.same_edges(ref)) return false;
            const auto other=tail_test(b);
            if (!other || (*other)->second.ins.length!=length) return false;
            const auto ins=image.at((*other)->first,true);
            if (ins.size()<length || !std::equal(bytes.begin(),bytes.begin()+length,ins.begin())) return false;
            const auto op=std::prev(b.last)->second.ins.mnemonic;
            if (b.taken==ref.taken ? op!=branch : !(opposite(branch,op) || opposite(op,branch))) return false;
        }
        // Insert just before the synthetic exit, then recompute incoming
        // edges and dominators. Original instructions remain available.
        const auto latch=exit++;
        blocks.emplace_back(blocks.back());
        for (unsigned i=0;i<latch;++i) {
            auto &b=blocks[i];
            if (b.next==latch) b.next=exit;
            if (b.taken==latch) b.taken=exit;
        }
        const auto &source=blocks[first];
        blocks[latch]={*test,source.last,source.next,source.taken};
        for (auto id:latches) {
            auto &b=blocks[id];
            b.last=std::prev(b.last,2);
            b.next=latch;
            b.taken=none;
        }
        return true;
    }
    static std::optional<It> epilogue(const Image &image,const ScalarFrame &frame,It tail,It ret) {
        for (;;) {
            const auto n=ret->second.ins.length;
            if (n!=tail->second.ins.length) return {};
            const auto a=image.at(ret->first,true),b=image.at(tail->first,true);
            if (a.size()<n || b.size()<n || !std::equal(a.begin(),a.begin()+n,b.begin())) return {};
            if (tail==frame.restore) return ret;
            if (ret==frame.body || ret->second.incoming) return {};
            --ret;
            --tail;
        }
    }

    // This projection is private to structured rendering. Numbered
    // blocks and all actual control transfers come from the frozen CFG.
    // Trim the common frame and give each duplicate epilogue an empty
    // region leading to the same synthetic exit.
    bool project(const Image &image,const FunctionCode &code,const ScalarFrame &frame) {
        const auto &cfg=function_cfg(image,code);
        const auto begin=cfg.index_at(frame.body->first),end=cfg.index_at(frame.restore->first);
        if (begin>=end || end==none || cfg.has_extra_entry(code.ops.begin()->first)) return false;
        const auto tail=std::prev(code.ops.end());
        std::vector<unsigned> region(cfg.blocks.size(),none);
        auto it=frame.body;
        for (unsigned id=cfg.owner[begin];id<=cfg.owner[end] && it!=frame.restore;++id) {
            const auto &b=cfg.blocks[id];
            const auto first=it;
            const auto last=std::min(b.last+1,end);
            for (auto n=std::max(b.first,begin);n<last;++n,++it)
                if (it->second.remote_label) return false;
            region[id]=static_cast<unsigned>(blocks.size());
            const auto &op=std::prev(it)->second;
            if (op.ins.meta.category==ZYDIS_CATEGORY_RET) {
                const auto ep=epilogue(image,frame,tail,std::prev(it));
                if (!ep || (*ep)->first<first->first) return false;
                multi_exit=true;
                if (*ep!=first) blocks.push_back({first,*ep,region[id]+1});
                blocks.push_back({*ep,*ep});
                continue;
            }
            if (b.last<end && b.exit!=FunctionCFG::Exit::None) return false;
            if (b.taken!=none && b.last<end) {
                const auto kind=op.ins.meta.category;
                if (!op.direct || !op.destination || !op.ins.raw.imm[0].is_relative ||
                    *op.direct<frame.body->first || *op.direct>frame.restore->first ||
                    (kind==ZYDIS_CATEGORY_UNCOND_BR && op.ins.mnemonic!=ZYDIS_MNEMONIC_JMP)) return false;
            }
            const auto next=b.last>=end || b.fall!=none ? region[id]+1 : none;
            const auto taken=b.last>=end ? none : b.taken;
            if (next==none && taken==none) return false;
            blocks.push_back({first,it,next,taken});
        }
        if (it!=frame.restore) return false;
        exit=static_cast<unsigned>(blocks.size());
        if (cfg.blocks[cfg.owner[end]].first==end) region[cfg.owner[end]]=exit;
        for (auto &b:blocks) {
            if (b.first==b.last) b.next=exit;
            if (b.taken!=none && (b.taken=region[b.taken])==none) return false;
        }
        blocks.push_back({frame.restore,frame.restore});
        return regions(image,true);
    }

    // Only the normalized projection acquires a synthetic exit or a
    // factored comparison. Use the shared dominance implementation in
    // both directions to label regions, without per-block bit matrices.
    bool regions(const Image &image,bool factor) {
        const auto count=blocks.size();
        std::vector<unsigned> offsets(count+1),reverse(count+1),edges;
        edges.reserve(count*2);
        for (unsigned i=0;i<exit;++i) {
            blocks[i].each([&](unsigned dst) {
                edges.push_back(dst);
                ++reverse[dst+1];
            });
            offsets[i+1]=static_cast<unsigned>(edges.size());
        }
        offsets.back()=offsets[exit];
        for (unsigned i=0;i<count;++i) reverse[i+1]+=reverse[i];
        std::vector<unsigned> parents(edges.size());
        auto cursors=reverse;
        for (unsigned i=0;i<exit;++i)
            blocks[i].each([&](unsigned dst) {parents[cursors[dst]++]=i;});
        const auto incoming=[&](unsigned id) {
            return std::span(parents).subspan(reverse[id],reverse[id+1]-reverse[id]);
        };
        const auto &dom=dominance.emplace(0,offsets,edges,[&](unsigned id,auto visit) {
            for (auto pred:incoming(id)) visit(pred);
        });
        std::vector<std::vector<unsigned>> latches(count);
        for (unsigned i=0;i<count;++i) {
            if (!dom.reachable(i)) return false;
            blocks[i].each([&](unsigned dst) {
                if (dom.dominates(dst,i)) latches[dst].push_back(i);
            });
        }
        if (factor) {
            bool changed=false;
            for (const auto &tails:latches)
                if (tails.size()>1) changed|=factor_latches(image,tails);
            if (changed) return regions(image,false);
        }
        const Dominators post(exit,reverse,parents,[&](unsigned id,auto visit) { blocks[id].each(visit); });
        for (unsigned i=0;i<exit;++i) {
            if (!post.reachable(i)) return false;
            auto &block=blocks[i];
            block.required=dom.dominates(i,exit);
            block.join=post.immediate(i);
            if (incoming(i).size()==1) block.only_pred=incoming(i).front();
        }

        std::vector<unsigned> member(count,none);
        auto remaining=64*count;
        for (unsigned head=0;head<exit;++head) {
            const auto &tails=latches[head];
            if (tails.empty()) continue;
            cyclic=true;
            auto &h=blocks[head];
            h.latch=tails.front();
            // All edges back to a top-tested loop are one iteration
            // region. Stop the reverse walk at the header itself.
            const auto include=[&](unsigned id) {
                if (member[id]==head) return;
                member[id]=head;
                h.loop.push_back(id);
            };
            include(head);
            for (auto id:tails) include(id);
            for (std::size_t i=1;i<h.loop.size();++i) {
                const auto id=h.loop[i];
                if (!dom.dominates(head,id)) return false;
                const auto pred=incoming(id);
                if (pred.size()>remaining) return false;
                remaining-=pred.size();
                for (auto from:pred) include(from);
            }
            // A normal exit must belong to the header or sole latch.
            // Additional escapes must separately prove a pure return.
            const auto outside=[&](unsigned id) {return id!=none && member[id]!=head;};
            const auto guard=outside(h.next) || outside(h.taken) ? head : h.latch;
            if (guard!=head && tails.size()!=1) return false;
            for (auto id:h.loop) {
                auto &b=blocks[id];
                if (!outside(b.next) && !outside(b.taken)) continue;
                if (!b.split() || (outside(b.next) && outside(b.taken))) return false;
                const auto out=outside(b.next) ? b.next : b.taken;
                if (id==guard) h.exit=out;
                else {
                    if (b.escape!=none) return false;
                    b.escape=out;
                }
            }
            if (h.exit==none) return false;
        }
        return true;
    }

    // Pure straight-line returns can leave the enclosing region early.
    // Never speculate a load, call or store from a guarded block.
    bool pure_tail(unsigned block) const {
        for (unsigned steps=0;block!=exit;++steps) {
            if (block>=exit || steps>=exit) return false;
            const auto &b=blocks[block];
            if (b.observes || b.split() || !b.loop.empty()) return false;
            block=b.next!=none ? b.next : b.taken;
        }
        return true;
    }
    // A compiler may take one or more iterations out of a loop. The
    // remaining path of each peeled block must lead to the same header.
    bool leads_to_loop(unsigned p,unsigned head) const {
        for (unsigned steps=0;p!=head;++steps) {
            if (p>=exit || steps>=exit || !blocks[p].loop.empty()) return false;
            const auto &b=blocks[p];
            if (b.split()) {
                const bool a=pure_tail(b.taken),d=pure_tail(b.next);
                if (a==d) return false;
                p=a ? b.next : b.taken;
            } else p=b.next!=none ? b.next : b.taken;
        }
        return true;
    }

    // Schedule the regions once, before assigning values. A block can
    // occur twice in mutually exclusive arms. Intervals hidden from the
    // current arm replace copying a visited set at each nesting level.
    // The agenda and all borrowed region IDs live for this lowering only.
    bool schedule(ScalarSchedule &program,bool back_edge,bool combine,
                  const std::function<std::pair<unsigned,unsigned>(unsigned)> &range={}) const {
        using Op=ScalarSchedule::Op;
        auto &events=program.events;
        events.reserve(2*exit+2);
        unsigned tail=0,remaining=std::max(128u,8*exit),covered=0;
        struct Interval {unsigned first,last;};
        std::vector<Interval> hidden;
        std::vector<unsigned> active(exit+1);
        std::vector<bool> visited(exit);
        const auto seen=[&](unsigned block) {
            const auto at=active[block];
            if (!at) return false;
            auto it=std::ranges::upper_bound(hidden,at,{},&Interval::first);
            return it==hidden.begin() || std::prev(it)->last<=at;
        };
        const auto body=[&](unsigned block,bool temporary=false) {
            if (block>=exit || !remaining || seen(block)) return false;
            --remaining;
            if (!visited[block]) {
                ++covered;
                visited[block]=true;
            }
            if (!temporary) active[block]=static_cast<unsigned>(events.size());
            const auto [first,end]=range ? range(block) : std::pair{block,block+1};
            for (auto i=first;i<end;++i) tail=program.append(Op::Body,i,tail);
            return first<end;
        };
        struct Scope {
            unsigned owner,stop,opened,other=none,then=none,guard=none;
        };
        std::vector<Scope> agenda;
        unsigned at=0,stop=exit,opened=none,conditional=0;
        for (;;) {
            if (at==stop) {
                if (agenda.empty()) break;
                auto &scope=agenda.back();
                const auto owner=scope.owner;
                if (events[owner].op==Op::Branch) {
                    if (scope.then==none) {
                        const auto marker=program.append(Op::Else,owner);
                        hidden.push_back({owner,marker});
                        scope.then=tail;
                        tail=events[owner].parents[0];
                        at=scope.other;
                        continue;
                    }
                    hidden.pop_back();
                    --conditional;
                    tail=program.append(Op::Join,owner,scope.then,tail);
                } else {
                    const auto &head=blocks[events[owner].part];
                    if (events[owner].post_test) {
                        const auto &latch=blocks[head.latch];
                        if (!body(head.latch) || !latch.split() || !latch.reaches(head.exit)) return false;
                        program.append(Op::Guard,owner,tail,none,latch.taken==head.exit);
                        scope.guard=tail;
                    }
                    if (!std::ranges::all_of(head.loop,seen)) return false;
                    events[owner].parents[1]=tail;
                    tail=program.append(Op::End,owner,scope.guard);
                    events[owner].partner=tail;
                    at=head.exit;
                }
                stop=scope.stop;
                opened=scope.opened;
                agenda.pop_back();
                continue;
            }
            if (at>=exit || seen(at)) return false;
            const auto &b=blocks[at];
            if (!b.loop.empty() && at!=opened) {
                const bool bottom=b.latch==at || !b.reaches(b.exit);
                tail=program.append(Op::Loop,at,tail);
                events[tail].post_test=bottom;
                auto &scope=agenda.emplace_back(Scope{tail,stop,opened});
                if (bottom) {
                    opened=at;
                    stop=b.latch;
                } else {
                    if (!body(at) || !b.split()) return false;
                    program.append(Op::Guard,scope.owner,tail,none,b.taken==b.exit);
                    scope.guard=tail;
                    opened=none;
                    stop=at;
                    at=b.taken==b.exit ? b.next : b.taken;
                }
                continue;
            }
            if (!body(at)) return false;
            if (!b.split()) {
                at=b.next!=none ? b.next : b.taken;
                continue;
            }
            auto join=b.join,yes=b.taken,no=b.next;
            if (join==none) return false;
            // Combine two tests only if the second test has no effects
            // and has just this predecessor. Neither path can reuse its
            // flags after a short-circuit comparison.
            if (combine && multi_exit && !cyclic) for (const bool taken:{true,false}) {
                const auto common=taken ? yes : no,other=taken ? no : yes;
                const auto &test=blocks[other];
                if (common==join || !test.split() || test.taken==test.next || test.only_pred!=at ||
                    test.observes || test.writes || !test.reaches(common) || pure_tail(common)) continue;
                events[tail].reverse=!taken;
                if (!body(other)) return false;
                events[tail].op=Op::Either;
                events[tail].reverse=test.next==common;
                yes=common;
                no=test.next==common ? test.taken : test.next;
                break;
            }
            auto escape=b.escape;
            const bool top=!conditional && stop==exit;
            const bool peeling=conditional && !blocks[stop].loop.empty() && !seen(stop);
            if (escape==none && (top || peeling) && (multi_exit || back_edge) &&
                (join==exit || (back_edge && pure_tail(join)))) {
                const bool a=pure_tail(yes),d=pure_tail(no);
                if (a!=d) escape=a ? yes : no;
                else if (top && !a) {
                    if (!blocks[yes].loop.empty() && leads_to_loop(no,yes)) join=yes;
                    else if (!blocks[no].loop.empty() && leads_to_loop(yes,no)) join=no;
                }
            }
            if (escape!=none) {
                if ((conditional && !peeling) || !pure_tail(escape)) return false;
                const auto owner=program.append(Op::Early,at,tail,none,no==escape);
                // The straight tail can also follow the loop. Its
                // definitions are visible only to this early result.
                for (auto q=escape;q!=exit;) {
                    if (!body(q,true)) return false;
                    const auto &next=blocks[q];
                    q=next.next!=none ? next.next : next.taken;
                }
                program.append(Op::Leave,owner,tail);
                tail=events[owner].parents[0];
                at=no==escape ? yes : no;
                continue;
            }
            const bool reverse=multi_exit && blocks[yes].split() && !blocks[no].split();
            if (reverse) std::swap(yes,no);
            const auto owner=program.append(Op::Branch,at,tail,none,reverse);
            agenda.push_back({owner,stop,opened,no});
            ++conditional;
            at=yes;
            stop=join;
            opened=none;
        }
        program.append(Op::Result,exit,tail);
        return covered==exit;
    }
};

// Registers and proven stack slots share a namespace. Zero means "no
// reaching definition". Integer instructions create immutable values.
// External reads are ordered effects, never interned or speculated.
enum class Kind { Input,Constant,Lookup,Insert,Truncate,Extend,Sign,Binary,Divide,Remainder,Compare,Either,Select,Minimum,Maximum,
                  Address,Load,Store,Call,Accumulator,LoopPhi,Snapshot,Begin,Guard,End,Branch,Else,Join,Early,Return };
struct Node {
    Kind kind;
    unsigned width;
    U32 ip;
    Id a=0,b=0,c=0;
    Mn op=ZYDIS_MNEMONIC_INVALID;
    Mask value=0;
    unsigned uses=0;
    bool conditional=false;
    bool inverted=false;
};
struct ScalarFlags {
    Id left=0,right=0;
    Mn condition=ZYDIS_MNEMONIC_INVALID;
};

// Scratch within one physical region. All external operands are
// immutable bindings from ScalarSchedule, including on an empty arm.
struct ScalarScratch : ScalarFlags {
    std::vector<Id> id;
    explicit ScalarScratch(unsigned count):id(count) {}
    ScalarScratch(const ScalarScratch &)=delete;
    ScalarScratch &operator=(const ScalarScratch &)=delete;
};
struct LoopValues {
    std::vector<Id> phis;
    std::vector<Id> order;
};
struct BranchValues {
    std::vector<Id> phis;
    Id begin=0;
    bool effects=false,then_effects=false,else_effects=false;
};
struct Arguments {
    U32 target;
    std::array<Id,6> regs{};
};

// In an optimized wrapper, the nonvolatile temporaries may be saved
// directly in the incoming home area, on the stack, or both. Recognize
// the balanced frame before treating any as SSA locations. The graph
// also checks that no path jumps around the stack adjustment or POPs.
// This is disjoint from ScalarFrame's RBP and scalar spill handling.
struct CallSaves {
    Mask saved=0;
    IncomingHomes inputs;
    bool spilled=false;
    std::array<const FunctionOp *,4> restores{};
    bool restores_slot(const FunctionOp &op) const {
        return restores.front() && std::find(restores.begin(),restores.end(),&op)!=restores.end();
    }
    bool match(ScalarFrame &f,const Image &image,const FunctionCode &code) {
        const bool sysv=image.sysv_abi();
        auto first=f.body,last=f.restore;
        const auto available=[&](Reg r) {
            return r>=ZYDIS_REGISTER_RAX && r<=ZYDIS_REGISTER_R15 &&
                   r!=ZYDIS_REGISTER_RSP && r!=ZYDIS_REGISTER_RBP && nonvolatile_gpr(r,sysv);
        };
        std::array<Reg,4> homes{};
        unsigned count=0;
        while (!sysv && first!=last) {
            const auto &op=first->second;
            if (inputs.save(op)) {
                if (homes[op.ops[0].mem.disp.value/8-1]!=ZYDIS_REGISTER_NONE) return false;
                ++first;
                spilled=true;
                continue;
            }
            const auto &a=op.ops[0],&b=op.ops[1];
            if (op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || a.size!=64 ||
                !frame_slot(a,64) || a.mem.base!=ZYDIS_REGISTER_RSP ||
                b.type!=ZYDIS_OPERAND_TYPE_REGISTER || !available(b.reg.value)) break;
            const auto off=a.mem.disp.value;
            if (off<8 || off>32 || off%8 || inputs.bits[off/8-1] || homes[off/8-1]!=ZYDIS_REGISTER_NONE ||
                (saved&bit(reg_id(b.reg.value)))) return false;
            homes[off/8-1]=b.reg.value;
            saved|=bit(reg_id(b.reg.value));
            ++first;
            ++count;
        }
        while (first!=last && first->second.ins.mnemonic==ZYDIS_MNEMONIC_PUSH) {
            const auto &v=first->second.ops[0];
            if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !available(v.reg.value) ||
                (saved&bit(reg_id(v.reg.value)))) return false;
            if (last->second.incoming) return false;
            const auto &pop=(--last)->second;
            if (pop.ins.mnemonic!=ZYDIS_MNEMONIC_POP || pop.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                pop.ops[0].reg.value!=v.reg.value) return false;
            f.top-=8;
            saved|=bit(reg_id(v.reg.value));
            ++first;
        }
        if ((!saved && !spilled) || first==last) return false;
        const auto adjust=[](const FunctionOp &op,Mn m) {
            if (op.ins.mnemonic!=m || op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                op.ops[0].reg.value!=ZYDIS_REGISTER_RSP || op.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE)
                return std::int64_t{0};
            return static_cast<std::int64_t>(op.ops[1].imm.value.s);
        };
        const auto extra=adjust(first->second,ZYDIS_MNEMONIC_SUB);
        if (extra) {
            if (extra<0 || extra>0x100000 || extra%8 || last->second.incoming ||
                adjust((--last)->second,ZYDIS_MNEMONIC_ADD)!=extra) return false;
            ++first;
        }
        if (first==last || (!sysv && extra<32)) return false;
        f.sp=f.bottom=f.top-extra;
        // A final computation on the accumulator can follow or separate
        // the restores. No restored register may be read or changed again.
        Mask touched=0;
        auto pos=last;
        unsigned done=0;
        while (done<count) {
            if (pos==first || pos->second.incoming) return false;
            const auto &[pc,op]=*--pos;
            const auto &dst=op.ops[0],&src=op.ops[1];
            if (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && dst.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                dst.size==64 && frame_slot(src,64) && src.mem.base==ZYDIS_REGISTER_RSP) {
                const auto off=f.sp+src.mem.disp.value;
                if (off>=8 && off<=32 && !(off%8) && homes[off/8-1]==dst.reg.value) {
                    if (touched&bit(reg_id(dst.reg.value))) return false;
                    homes[off/8-1]=ZYDIS_REGISTER_NONE;
                    restores[done++]=&op;
                    continue;
                }
            }
            if (op.ins.meta.category==ZYDIS_CATEGORY_CALL || op.ins.meta.category==ZYDIS_CATEGORY_RET ||
                op.ins.meta.category==ZYDIS_CATEGORY_COND_BR || op.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR)
                return false;
            const auto instruction=micro_op(image,code,pc,op);
            if (!instruction) return false;
            for (const auto &v:instruction.operands) {
                if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) return false;
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                    const auto id=reg_id(v.reg.value);
                    if (id!=none) touched|=bit(id);
                    else if (v.reg.value>=ZYDIS_REGISTER_AH && v.reg.value<=ZYDIS_REGISTER_BH) return false;
                }
            }
        }
        f.body=first;
        f.restore=last;
        return true;
    }
};

// Folding a constant discards operands the renderer no longer needs.
// Keep those edges separately so tracing cannot change value identity,
// use counts or the decision to materialize a temporary.
struct FoldSources {
    struct Edge { Id a,b,from,previous; };
    std::vector<Edge> edges;
    std::vector<Id> first;
    void link(Id id,Id a,Id b=0,Id from=0) {
        if (first.size()<=id) first.resize(id+1);
        edges.push_back({a,b,from,first[id]});
        first[id]=static_cast<Id>(edges.size());
    }
    void append(std::vector<Id> &pending,Id id,Id root) const {
        if (id>=first.size()) return;
        for (auto link=first[id];link;) {
            const auto &edge=edges[link-1];
            if (edge.from<=root) {
                pending.push_back(edge.a);
                if (edge.b) pending.push_back(edge.b);
            }
            link=edge.previous;
        }
    }
};

// A table whose arms only select a scalar can be contracted at its
// comparison. Keep all machine PCs in the proof, including the default,
// repeated destinations and detached arms after a RET. The residual CFG
// must then close independently. No rewritten instructions are decoded.
struct ScalarSelection {
    struct Choice { U32 target; Mask value; Mn operation=ZYDIS_MNEMONIC_MOV; };
    std::vector<Choice> choices;
    std::set<U32> covered;
    U32 compare=0,join=0;
    unsigned selector=none,output=none,width=0;
    Mask killed=0;
    bool carried=false,passthrough=false;
    // A no-op arm can point directly at the first instruction after the
    // table. Locate a real arm-to-join edge before classifying any arm.
    bool witness(const FunctionCode &code,U32 target) {
        auto it=code.ops.find(target);
        if (it==code.ops.end()) return false;
        while (it!=code.ops.end() && it->second.ins.mnemonic==ZYDIS_MNEMONIC_NOP) ++it;
        if (it==code.ops.end()) return false;
        ++it;
        while (it!=code.ops.end() && !it->second.incoming && it->second.ins.mnemonic==ZYDIS_MNEMONIC_NOP)
            ++it;
        if (it==code.ops.end() || it->second.incoming || it->second.ins.mnemonic!=ZYDIS_MNEMONIC_JMP ||
            !it->second.direct || !it->second.destination) return false;
        join=*it->second.direct;
        return true;
    }

    // Every path sets the same register to a complete value, then either
    // jumps or falls through to the same instruction. Skip padding only
    // when it cannot itself be another path's entry.
    bool arm(const FunctionCode &code,U32 target) {
        if (target==join) {
            carried=passthrough=true;
            choices.push_back({target,0,ZYDIS_MNEMONIC_NOP});
            return true;
        }
        auto it=code.ops.find(target);
        if (it==code.ops.end()) return false;
        const auto advance=[&]() {
            const auto after=std::uint64_t(it->first)+it->second.ins.length;
            covered.insert(it->first);
            ++it;
            return it!=code.ops.end() && it->first==after;
        };
        while (it->second.ins.mnemonic==ZYDIS_MNEMONIC_NOP)
            if (!advance() || it->second.incoming) return false;
        const auto &op=it->second;
        const auto m=op.ins.mnemonic;
        auto value=direct_gpr_literal(op.ins,op.ops);
        if (!value && op.ins.mnemonic==ZYDIS_MNEMONIC_OR && op.ins.operand_count_visible==2 &&
            op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && (op.ops[0].size==32 || op.ops[0].size==64) &&
            op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
            (op.ops[1].imm.value.u&mask(op.ops[0].size))==mask(op.ops[0].size)) value=mask(op.ops[0].size);
        Mn operation=ZYDIS_MNEMONIC_MOV;
        if (!value) {
            const auto &dst=op.ops[0];
            const auto count=op.ins.operand_count_visible;
            if (!count || dst.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                (dst.size!=32 && dst.size!=64)) return false;
            if (m==ZYDIS_MNEMONIC_NOT && count==1) value=0;
            else {
                const bool binary=m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB ||
                    m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_AND ||
                    m==ZYDIS_MNEMONIC_ROL || m==ZYDIS_MNEMONIC_ROR;
                if (!(binary && count==2) && !(m==ZYDIS_MNEMONIC_IMUL && count==3 &&
                    op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[1].reg.value==dst.reg.value))
                    return false;
                const auto &amount=op.ops[count-1];
                if (amount.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return false;
                value=amount.imm.value.u&mask(dst.size);
                if (m==ZYDIS_MNEMONIC_ROL || m==ZYDIS_MNEMONIC_ROR) *value&=dst.size-1;
            }
            carried=true;
            operation=m;
        }
        const auto dst=reg_id(op.ops[0].reg.value);
        if (dst==none || (output!=none && (output!=dst || width!=op.ops[0].size))) return false;
        output=dst;
        width=op.ops[0].size;
        if (!advance()) return false;
        while (!it->second.incoming && it->second.ins.mnemonic==ZYDIS_MNEMONIC_NOP)
            if (!advance()) return false;
        auto next=it->first;
        if (!it->second.incoming && it->second.ins.mnemonic==ZYDIS_MNEMONIC_JMP) {
            if (!it->second.direct || !it->second.destination || !it->second.ins.raw.imm[0].is_relative)
                return false;
            covered.insert(it->first);
            next=*it->second.direct;
        }
        if (next!=join) return false;
        choices.push_back({target,*value,operation});
        return true;
    }

    bool table(const FunctionCode &code,U32 jump,const SwitchTable &t) {
        if (!t.otherwise || t.possible() || t.prefix || t.roots_only || !t.other_local.empty() ||
            t.targets.empty() || !t.table_load || t.remap_load || t.subscript>=reg_count ||
            t.targets.size()>320/4) return false; // even "0:0," needs 4 bytes per arm
        compare=t.compare;
        auto it=code.ops.find(compare);
        if (it==code.ops.end()) return false;
        const auto &cmp=it->second;
        if (cmp.ins.mnemonic!=ZYDIS_MNEMONIC_CMP || cmp.ins.operand_count_visible!=2 ||
            cmp.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || cmp.ops[0].size!=32 ||
            cmp.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
            cmp.ops[1].imm.value.u!=t.targets.size()-1) return false;
        selector=reg_id(cmp.ops[0].reg.value);
        if (selector!=t.subscript) return false;
        auto next=std::uint64_t(compare)+cmp.ins.length;
        if (++it==code.ops.end() || it->first!=next || it->second.incoming ||
            it->second.ins.mnemonic!=ZYDIS_MNEMONIC_JNBE || it->second.direct!=t.otherwise ||
            !it->second.destination) return false;
        covered.insert(it->first);
        next+=it->second.ins.length;
        bool loaded=false;
        for (++it;it!=code.ops.end() && it->first<=jump;++it) {
            const auto &[ip,op]=*it;
            const auto &ins=op.ins;
            if (ip!=next || op.incoming || !ins.operand_count_visible ||
                op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
            covered.insert(ip);
            next+=ins.length;
            const auto dst=reg_id(op.ops[0].reg.value);
            if (dst==none) return false;
            if (ip==jump)
                return loaded && ins.mnemonic==ZYDIS_MNEMONIC_JMP && !op.direct && (killed&bit(dst));
            if (ins.operand_count_visible!=2 || (op.ops[0].size!=32 && op.ops[0].size!=64)) return false;
            const auto &src=op.ops[1];
            if (ip==t.table_load) {
                if (src.type!=ZYDIS_OPERAND_TYPE_MEMORY || reg_id(src.mem.index)!=selector ||
                    (killed&bit(selector)) ||
                    (ins.mnemonic!=ZYDIS_MNEMONIC_MOV && ins.mnemonic!=ZYDIS_MNEMONIC_MOVSXD)) return false;
                loaded=true;
            } else if (ins.mnemonic==ZYDIS_MNEMONIC_LEA) {
                if (src.type!=ZYDIS_OPERAND_TYPE_MEMORY || src.mem.base!=ZYDIS_REGISTER_RIP ||
                    src.mem.index!=ZYDIS_REGISTER_NONE) return false;
            } else if (ins.mnemonic!=ZYDIS_MNEMONIC_ADD || src.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                       reg_id(src.reg.value)==none) return false;
            killed|=bit(dst);
        }
        return false;
    }

    bool prove(const Image &image,const FunctionCode &code,U32 jump,const SwitchTable &t,
               std::map<U32,unsigned> &edges) {
        if (!table(code,jump,t)) return false;
        if (!std::any_of(t.targets.begin(),t.targets.end(),[&](U32 target){return witness(code,target);}) &&
            !witness(code,*t.otherwise)) return false;
        for (const auto target:t.targets) {
            ++edges[target]; // count alias slots separately
            if (!arm(code,target)) return false;
        }
        if (!arm(code,*t.otherwise) || join<=jump || output==none ||
            (carried && (killed&bit(output)))) return false;
        killed|=bit(output);
        const Mask allowed=(image.sysv_abi() ? sysv64_abi : win64_abi).volatile_gpr;
        return !(killed&~allowed) &&
            (!(killed&bit(2)) || dead_from(image,code,join,ZYDIS_REGISTER_RDX));
    }
};

struct ScalarSwitch {
    std::pmr::monotonic_buffer_resource storage;
    FunctionCode flow{&storage};
    std::map<U32,ScalarSelection> selections;
    std::map<U32,unsigned> saves;
    Mask saved=0;
    std::optional<ScalarFrame> frame;

    const ScalarSelection *find(U32 ip) const {
        const auto it=selections.find(ip);
        return it==selections.end() ? nullptr : &it->second;
    }

    // An allocated Win64 leaf can spill a nonvolatile register only on
    // the path that uses it. Validate the live save mask at each join,
    // including both sides of the loop, before hiding a single transfer.
    bool fixed_frame(const Image &image,U32 entry,bool has_stack) {
        auto first=flow.ops.begin();
        const auto tail=std::prev(flow.ops.end());
        if (flow.ops.size()<3 || first->second.incoming) return false;
        auto restore=std::prev(tail);
        const auto adjustment=[](const FunctionOp &op,Mn kind) -> unsigned {
            if (op.ins.mnemonic!=kind || op.ins.operand_count_visible!=2 ||
                op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.ops[0].reg.value!=ZYDIS_REGISTER_RSP ||
                op.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || op.ops[1].imm.value.u>0x100000) return 0;
            return static_cast<unsigned>(op.ops[1].imm.value.u);
        };
        const auto allocation=adjustment(first->second,ZYDIS_MNEMONIC_SUB);
        if (!allocation) {
            if (has_stack) return false;
            frame.emplace(ScalarFrame{first,tail});
            return true;
        }
        if (image.sysv_abi() || !flow.bound || allocation%16!=8 || tail->second.incoming ||
            restore==first || adjustment(restore->second,ZYDIS_MNEMONIC_ADD)!=allocation) return false;
        const Image::FrameOp proof{Image::FrameOp::Allocate,first->second.ins.length,0,allocation};
        if (!image.matches_primary_frame(entry,entry+proof.end,std::span(&proof,1))) return false;
        ++first;
        if (first==restore) return false;
        std::map<std::int64_t,unsigned> owner;
        std::map<unsigned,std::int64_t> offsets;
        std::map<U32,Mask> states;
        std::vector<It> pending;
        const auto enqueue=[&](It next,Mask active) {
            if (next==flow.ops.end() || next->first<first->first || next->first>restore->first) return false;
            const auto [found,fresh]=states.emplace(next->first,active);
            if (fresh) pending.push_back(next);
            return found->second==active;
        };
        if (!enqueue(first,0)) return false;
        for (unsigned n=0;n<pending.size();++n) {
            const auto it=pending[n];
            const auto &[ip,op]=*it;
            auto active=states.at(ip);
            if (it==restore) {
                if (active) return false;
                continue;
            }
            const auto &ins=op.ins;
            if (ins.meta.category==ZYDIS_CATEGORY_RET || ins.meta.category==ZYDIS_CATEGORY_PUSH ||
                ins.meta.category==ZYDIS_CATEGORY_POP) return false;
            const auto &v=op.ops;
            if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && ins.operand_count_visible==2 &&
                (frame_slot(v[0],64) || frame_slot(v[1],64))) {
                const bool load=frame_slot(v[1],64);
                const auto &slot=v[load ? 1 : 0],&reg=v[load ? 0 : 1];
                const auto at=slot.mem.disp.value;
                if (slot.size!=64 || slot.mem.base!=ZYDIS_REGISTER_RSP || at<0 || at%8 ||
                    (at+8>allocation && (at<allocation+8 || at+8>allocation+40)) ||
                    reg.type!=ZYDIS_OPERAND_TYPE_REGISTER || reg.size!=64 ||
                    !win64_nonvolatile_gpr(reg.reg.value)) return false;
                const auto r=reg_id(reg.reg.value);
                if (r==none || owner.try_emplace(at,r).first->second!=r ||
                    offsets.try_emplace(r,at).first->second!=at || bool(active&bit(r))!=load) return false;
                active^=bit(r);
                saved|=bit(r);
                saves.emplace(ip,r);
            } else {
                const auto instruction=micro_op(image,flow,ip,op);
                if (!instruction) return false;
                for (const auto &v:instruction.operands) {
                    if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && ins.mnemonic!=ZYDIS_MNEMONIC_NOP &&
                        (gpr_number(v.mem.base)==4 || gpr_number(v.mem.index)==4 ||
                         (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE))) return false;
                    if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
                    const auto r=gpr_number(v.reg.value);
                    if (r==4 || (r>=0 && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
                        nonvolatile_gpr(enclosing64(v.reg.value),false) && !(active&bit(r)))) return false;
                }
            }
            const auto kind=ins.meta.category;
            if (kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR) {
                if (!op.direct || !enqueue(flow.ops.find(*op.direct),active)) return false;
                if (kind==ZYDIS_CATEGORY_UNCOND_BR) continue;
            }
            if (!enqueue(std::next(it),active)) return false;
        }
        if (states.size()+2!=flow.ops.size() || !states.contains(restore->first)) return false;
        frame.emplace(ScalarFrame{first,restore,-std::int64_t(allocation),0,0,-std::int64_t(allocation)});
        return true;
    }

    bool reduce(const Image &image,const FunctionCode &code,U32 entry) {
        if (code.switches.empty() || !code.local_dispatch_closed() ||
            code.ops.begin()->first!=entry || code.separate_cleanup || image.go_code(entry) ||
            (image.has_entry() && image.pe.entry_rva==entry)) return false;
        if (code.cfg_eh && function_cfg(image,code).has_extra_entry(entry)) return false;
        const auto sysv=image.sysv_abi();
        if (sysv ? (!image.is_elf() || (image.bytes[7]!=0 && image.bytes[7]!=3)) :
            (!windows_user_subsystem(image.pe.subsystem) || image.vectorcall_entry(entry))) return false;
        const auto end=std::uint64_t(code.ops.rbegin()->first)+code.ops.rbegin()->second.ins.length;
        const auto home=image.function_home(entry);
        if ((!home || home->first!=entry || home->second<end || code.inferred ||
             !code.bound || *code.bound<end) && !exported_loop(image,entry,code)) return false;
        // A continuation may be another comparison. Reject an instruction
        // shared across two selections, or an arm hiding a continuation.
        std::map<U32,unsigned> edges;
        std::set<U32> covered;
        U32 last_join=0;
        for (const auto &[jump,t]:code.switches) {
            const auto [it,fresh]=selections.try_emplace(t.compare);
            auto &selection=it->second;
            if (!fresh || !selection.prove(image,code,jump,t,edges)) return false;
            for (auto ip:selection.covered)
                if (!covered.insert(ip).second) return false;
            last_join=std::max(last_join,selection.join);
        }
        if (covered.contains(entry)) return false;
        for (const auto &[ip,selection]:selections)
            if (covered.contains(ip) || covered.contains(selection.join)) return false;
        bool has_stack=false;
        for (const auto &[ip,op]:code.ops) {
            const auto &ins=op.ins;
            const auto category=ins.meta.category;
            if (op.no_return || op.non_branch_entry || op.remote_label || op.names ||
                ins.address_width!=64 || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
                (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_BND | ZYDIS_ATTRIB_HAS_NOTRACK |
                                 ZYDIS_ATTRIB_HAS_SEGMENT | ZYDIS_ATTRIB_HAS_BRANCH_TAKEN |
                                 ZYDIS_ATTRIB_HAS_BRANCH_NOT_TAKEN)) || category==ZYDIS_CATEGORY_CALL)
                return false;
            if (category==ZYDIS_CATEGORY_COND_BR || category==ZYDIS_CATEGORY_UNCOND_BR) {
                if (!code.switches.contains(ip)) {
                    if (!op.direct || !op.destination || !ins.raw.imm[0].is_relative) return false;
                    ++edges[*op.direct];
                }
            }
            if (covered.contains(ip)) continue;
            if (category==ZYDIS_CATEGORY_PUSH || category==ZYDIS_CATEGORY_POP) return false;
            for (unsigned i=0;i<ins.operand_count_visible;++i) {
                const auto &v=op.ops[i];
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(v.reg.value)==4) has_stack=true;
                if (v.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                    (gpr_number(v.mem.base)==4 || gpr_number(v.mem.index)==4)) has_stack=true;
            }
            if (category==ZYDIS_CATEGORY_RET && (ins.length!=1 || ins.operand_count_visible)) return false;
            auto &copy=flow.ops[ip];
            copy.ins=ins;
            copy.direct=op.direct;
            std::copy_n(op.ops,ins.operand_count_visible,copy.ops);
        }
        for (const auto &[ip,op]:code.ops)
            if (op.incoming!=edges[ip]) return false;
        if (flow.ops.empty() || flow.ops.rbegin()->second.ins.mnemonic!=ZYDIS_MNEMONIC_RET)
            return false;
        // When the selected value is already the terminal result, the
        // ordinary switch listing conveys each entry and exit directly.
        // This pass is for an independent computation after the join.
        if (std::none_of(flow.ops.lower_bound(last_join),flow.ops.end(),[](const auto &item) {
            const auto &ins=item.second.ins;
            return ins.meta.category==ZYDIS_CATEGORY_COND_BR || ins.meta.category==ZYDIS_CATEGORY_CMOV ||
                   ins.mnemonic==ZYDIS_MNEMONIC_LEA || ins.mnemonic==ZYDIS_MNEMONIC_ADD ||
                   ins.mnemonic==ZYDIS_MNEMONIC_SUB || ins.mnemonic==ZYDIS_MNEMONIC_IMUL;
        })) return false;
        for (auto it=flow.ops.begin();it!=flow.ops.end();++it) {
            auto &[ip,op]=*it;
            const auto category=op.ins.meta.category;
            if (category==ZYDIS_CATEGORY_COND_BR || category==ZYDIS_CATEGORY_UNCOND_BR) {
                const auto branch=flow.ops.find(*op.direct);
                if (branch==flow.ops.end()) return false;
                op.destination=&branch->second;
                ++op.destination->incoming;
                flow.has_targets=true;
                flow.back_edge|=branch->first<=ip;
            }
            if (category!=ZYDIS_CATEGORY_UNCOND_BR && category!=ZYDIS_CATEGORY_RET) {
                const auto *selection=find(ip);
                const auto after=selection ? selection->join : std::uint64_t(ip)+op.ins.length;
                const auto next=std::next(it);
                if (next==flow.ops.end() || next->first!=after) return false;
            }
        }
        flow.bound=code.bound;
        std::vector<U32> contracted;
        for (const auto &[pc,selection]:selections) contracted.push_back(pc);
        flow.cfg=std::make_shared<const FunctionCFG>(flow,image.pe.subsystem,contracted);
        return fixed_frame(image,entry,has_stack);
    }
};

struct ScalarNodes {
    const Image &image;
    const FunctionCode &code;
    ScalarFrame frame;
    const Project *types;
    const U32 entry;
    const bool sysv;
    const ScalarSwitch *dispatch=nullptr;
    ScalarCalls &callees;
    unsigned callee_work=ScalarCalls::allowance;
    ScalarPlan graph;
    ScalarMemory storage;
    std::vector<Node> nodes{{Kind::Input,0,0}};
    std::vector<LoopValues> loops;
    std::vector<BranchValues> branches;
    std::vector<Arguments> calls;
    std::size_t node_budget() const {
        return std::clamp<std::size_t>(code.ops.size()*8,2048,65536);
    }
    U32 pc=0;
    unsigned conditional=0;
    bool homes=false,has_call=false,counted_only=false,loop_return=false;
    bool has_store=false,single_store_join=false,reduced_join=false,accessor=false;
    bool byte_predicate=false;
    bool direct_calls=false,guarded_loop=false,register_only=false,report_pair=false;
    std::optional<U32> final_rdx_write;
    CallSaves saves;
    const FunctionOp *prior_accumulator=nullptr;
    FoldSources *folds=nullptr;
    Id paired=0; // returned comparison of two ordered loads
    bool physical_return() const {return byte_predicate || prior_accumulator || report_pair;}
    unsigned splits=0,merges=0,cmovs=0,effects=0,return_width=0;
    std::array<Id,6> low_args{};
    const AbiDescriptor &abi() const {return sysv ? sysv64_abi : win64_abi;}
    std::span<const unsigned> arg_regs() const {return abi().gprs;}
    unsigned arg_count() const {return static_cast<unsigned>(arg_regs().size());}
    unsigned end() const {return reg_count+storage.size();}
    Mask volatile_regs() const {return abi().volatile_gpr;}
    unsigned location(const Operand &v) const {
        if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto r=gpr_number(v.reg.value);
            return r<0 ? none : static_cast<unsigned>(r);
        }
        if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || !storage.contains(pc)) return none;
        const auto lane=storage.lane(pc);
        return lane==none ? discarded : reg_count+lane;
    }
    bool stack_operand(const Operand &v,U32 ip,unsigned region) {
        const auto at=frame.offset(v);
        if (!at) return false;
        if (*at>=8 && !sysv && !(*at&7) && *at<=32) {
            if ((saves.saved || saves.spilled) && saves.inputs.bits[*at/8-1]!=v.size) return false;
            homes=true;
        } else if (*at<frame.bottom || *at+v.size/8>frame.top) return false;
        return storage.add(ip,{*at,v.size},v.actions,region);
    }
    // A straight-line accessor can spill its arguments and reload
    // them several times before reaching the actual object. Each
    // private definition must be consumed before the next overwrite.
    bool simple_accessor(bool set_byte,unsigned width) {
        // Let a declaration supply the result width. The normal slot
        // and alias checks must still prove that spills are private.
        const bool declared=types && types->typed(entry) && width && types->return_width(entry)==width &&
                            !storage.empty() && !has_store;
        if (((types || image.project) && !declared) || has_call || graph.exit!=1 || code.has_targets ||
            !graph.blocks.front().observes || !storage.all_consumed() ||
            (storage.empty() && !has_store && !frame.sp && !set_byte)) return false;
        bool read_object=false,result=false;
        const bool preserve=set_byte || (!width && has_store && !storage.empty());
        const FunctionOp *prior=nullptr;
        Reg store_base=ZYDIS_REGISTER_NONE;
        unsigned run=0;
        for (auto it=frame.body;it!=frame.restore;++it) {
            const auto &op=it->second;
            const auto m=op.ins.mnemonic;
            if (op.incoming || m==ZYDIS_MNEMONIC_DIV || m==ZYDIS_MNEMONIC_IDIV) return false;
            // Leave runs of initialization stores to the existing
            // interval renderer, which can show three or more at once.
            if (m==ZYDIS_MNEMONIC_MOV && op.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                op.ops[0].mem.segment==ZYDIS_REGISTER_DS && op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                if (op.ops[0].mem.base!=store_base) run=0;
                store_base=op.ops[0].mem.base;
                if (++run>=3) return false;
            } else run=0;
            if (m==ZYDIS_MNEMONIC_NOP) continue;
            if (set_byte && std::next(it)==frame.restore) break;
            if (preserve && accumulator_extension(m).source!=ZYDIS_REGISTER_NONE) return false;
            bool accumulator=false,full_write=false;
            for (unsigned i=0;i<op.ins.operand_count_visible;++i) {
                const auto &v=op.ops[i];
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && reg_id(v.reg.value)==0) {
                    accumulator=true;
                    full_write|=v.size>=32 && (v.actions&ZYDIS_OPERAND_ACTION_WRITE);
                    if (preserve && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) {
                        if (!full_write) return false;
                        prior=&op;
                    }
                }
                if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY) continue;
                accumulator|=reg_id(v.mem.base)==0 || reg_id(v.mem.index)==0;
                if (m==ZYDIS_MNEMONIC_LEA) continue;
                if (!storage.contains(it->first)) read_object|=(v.actions&ZYDIS_OPERAND_ACTION_MASK_READ)!=0;
            }
            // A constructor may leave its scratch pointer in RAX.
            // Require a full definition after the last other use.
            if (accumulator) result=full_write;
        }
        if (!set_byte && read_object && (result || (declared && width==8))) return true;
        // A byte predicate can leave unknown upper bits. For a setter
        // require a proven final scratch assignment, never a guessed
        // return value from the last address or store operand.
        if (set_byte ? !read_object : !prior) return false;
        byte_predicate=set_byte;
        prior_accumulator=prior;
        return true;
    }
    // An unnamed, closed, straight-line SysV leaf does not need branch or
    // memory effects to benefit from sharing live scalar definitions.
    // The existing SSA evaluator still has to prove every operation.
    bool prepare_register_body() {
        if (!sysv || types || image.project || !code.bound || code.back_edge || code.has_targets ||
            !code.local_branches_known() || frame.sp || frame.bp || graph.exit!=1 ||
            graph.multi_exit || graph.cyclic || code.ops.size()<=default_native_limit ||
            code.ops.size()>64 || frame.restore!=std::prev(code.ops.end()) ||
            std::uint64_t(frame.restore->first)+frame.restore->second.ins.length!=*code.bound)
            return false;
        std::optional<U32> rdx;
        for (auto it=frame.body;it!=frame.restore;++it) {
            const auto &[ip,op]=*it;
            const auto &ins=op.ins;
            if (op.incoming || op.remote_label || op.non_branch_entry) return false;
            if (ins.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
            switch (ins.meta.category) {
            case ZYDIS_CATEGORY_BINARY: case ZYDIS_CATEGORY_LOGICAL:
            case ZYDIS_CATEGORY_DATAXFER: case ZYDIS_CATEGORY_SHIFT: break;
            default:return false;
            }
            if (ins.mnemonic==ZYDIS_MNEMONIC_DIV || ins.mnemonic==ZYDIS_MNEMONIC_IDIV) return false;
            const auto instruction=micro_op(image,code,ip,op);
            if (!instruction || !ins.operand_count_visible) return false;
            for (const auto &v:instruction.operands) {
                if (v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !v.imm.is_relative) continue;
                if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
                if (v.reg.value==ZYDIS_REGISTER_RFLAGS || v.reg.value==ZYDIS_REGISTER_EFLAGS) {
                    if (v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) return false;
                    continue;
                }
                const auto id=reg_id(v.reg.value);
                if (id==none || !(volatile_regs()&bit(id)) || v.visibility!=ZYDIS_OPERAND_VISIBILITY_EXPLICIT ||
                    (v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) || (v.size!=32 && v.size!=64)) return false;
                if (id==2 && (v.actions&ZYDIS_OPERAND_ACTION_WRITE)) rdx=ip;
            }
        }
        final_rdx_write=rdx;
        return true;
    }

    bool prepare(unsigned width) {
        if (!frame.sp && !frame.bp && !types && !image.project && !code.back_edge &&
            !frame.body->second.incoming && (frame.body->second.ins.mnemonic==ZYDIS_MNEMONIC_PUSH ||
            (frame.body->second.ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
             frame.body->second.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY &&
             frame.body->second.ops[0].mem.base==ZYDIS_REGISTER_RSP)) &&
            std::any_of(frame.body,frame.restore,[](const auto &p){return p.second.ins.mnemonic==ZYDIS_MNEMONIC_CALL;})) {
            if (!saves.match(frame,image,code)) return false;
        }
        if (!graph.project(image,code,frame) ||
            (saves.restores.front() && graph.multi_exit)) return false;
        bool guarded_call=false;
        for (auto &block:graph.blocks) {
            splits+=block.split();
            for (auto it=block.first;it!=block.last;++it) {
                const auto &op=it->second;
                if (dispatch) {
                    if (const auto *choice=dispatch->find(it->first)) {
                        const auto old=choice->carried || choice->passthrough ? bit(choice->output) : 0;
                        block.reads|=(bit(choice->selector)|old)&~block.writes;
                        block.writes|=choice->killed;
                        if (choice->width==64) block.wide|=bit(choice->output);
                        continue;
                    }
                    if (const auto save=dispatch->saves.find(it->first);save!=dispatch->saves.end()) {
                        block.writes|=bit(save->second);
                        continue;
                    }
                }
                if (saves.restores_slot(op)) continue;
                cmovs+=op.ins.meta.category==ZYDIS_CATEGORY_CMOV;
                if (op.ins.meta.category==ZYDIS_CATEGORY_CALL) {
                    has_call=true;
                    guarded_call|=!block.required;
                    block.observes=true;
                    // The proved call summary can preserve an otherwise
                    // volatile location. Its incoming value must survive.
                    block.reads|=volatile_regs()&~block.writes;
                    block.writes|=volatile_regs();
                } else {
                    const auto instruction=micro_op(image,code,it->first,op);
                    if (!instruction) return false;
                    const auto regs=instruction.gprs();
                    block.reads|=regs.read&~block.writes;
                    for (auto set=regs.written&~block.writes;set;set&=set-1) {
                        const auto id=std::countr_zero(set);
                        if (instruction.gpr(id).replaced!=UINT64_MAX) block.reads|=bit(id);
                    }
                    block.writes|=regs.written;
                    block.wide|=regs.wide;
                    if (accumulator_extension(op.ins.mnemonic).high && (std::next(it)==block.last ||
                        std::next(it)->second.ins.mnemonic!=ZYDIS_MNEMONIC_IDIV)) return false;
                }
                for (unsigned i=0;i<op.ins.operand_count_visible;++i) {
                    const auto &v=op.ops[i];
                    if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && op.ins.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
                    if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && (v.mem.base==ZYDIS_REGISTER_RSP ||
                        v.mem.base==ZYDIS_REGISTER_RBP)) {
                        const auto index=static_cast<unsigned>(&block-graph.blocks.data());
                        if (op.ins.mnemonic==ZYDIS_MNEMONIC_LEA || !stack_operand(v,it->first,index)) return false;
                        if (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) block.writes|=bit(reg_count);
                        continue;
                    }
                    const auto id=v.type==ZYDIS_OPERAND_TYPE_REGISTER ? location(v) : none;
                    if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && op.ins.mnemonic!=ZYDIS_MNEMONIC_LEA)
                        block.observes=true;
                    if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                    if (id==none && v.type==ZYDIS_OPERAND_TYPE_MEMORY && op.ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
                        v.mem.type==ZYDIS_MEMOP_TYPE_MEM && v.mem.segment==ZYDIS_REGISTER_DS) {
                        has_store=true;
                        storage.external_write(it->first);
                        continue;
                    }
                    const auto available=volatile_regs()|saves.saved|(dispatch ? dispatch->saved : 0);
                    if (id==none || (!(available&bit(id)) && id!=reg_id(frame.scratch))) return false;
                }
            }
        }
        if (!storage.link(function_cfg(image,code),*graph.dominance,saves.spilled)) return false;
        storage.operands(
            [&](unsigned id,unsigned lane){graph.blocks[id].slot_reads.push_back(reg_count+lane);},
            [&](unsigned id,unsigned lane){graph.blocks[id].slot_writes.push_back(reg_count+lane);});
        graph.dominance.reset();
        if (dispatch) return !has_call;
        if (has_call) {
            if (!abi().call_frame(frame.sp) || storage.below(frame.sp+abi().shadow)) return false;
            // A local callee can establish the actual integer inputs
            // even if neither function spills its arguments. Require
            // a complete callee proof before accepting this extra view.
            // A guarded call inside a loop is still a sequenced effect.
            // Require a real scalar frame and independent, non-escaping
            // argument homes. The same direct-callee and width checks
            // below apply on every path, including the loop back edge.
            guarded_loop=graph.cyclic && guarded_call && homes && !storage.empty() &&
                !graph.multi_exit && !saves.spilled && !types && !image.project;
            if ((!homes || saves.spilled || guarded_call) && !types && !image.project &&
                !graph.cyclic && splits<=3 && cmovs<2) {
                direct_calls=true;
                return true;
            }
        }
        if (!splits && !cmovs && !has_call && !homes && !has_store && storage.empty() &&
            prepare_register_body()) {
            register_only=true;
            return true;
        }
        if (!splits && cmovs<2 && !code.back_edge) {
            const auto &last=std::prev(frame.restore)->second;
            const bool set_byte=!width && !has_store && last.ins.meta.category==ZYDIS_CATEGORY_SETCC &&
                last.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && last.ops[0].reg.value==ZYDIS_REGISTER_AL;
            if (!homes || set_byte) {
                accessor=simple_accessor(set_byte,width);
                if (!homes || accessor) return accessor;
            }
        }
        // Keep the existing register-only predicate/set folding unless
        // the graph also has distinct returns or a chain of selects.
        if (storage.empty()) {
            if ((graph.multi_exit && splits>=2) || (cmovs>=2 && !splits && !code.back_edge)) return true;
            if (has_store && !code.back_edge && splits==1 && !has_call && !types && !graph.multi_exit) {
                // Keep single branches only when a store and a proven
                // simplification of the joined value justify this view.
                single_store_join=true;
                return true;
            }
            if (!code.back_edge || splits<2) return false;
            // A guarded memory loop can share the final RET with its
            // bypass. Keep the usual register view unless we can prove
            // an exact trip count and preserve every observation.
            counted_only=std::any_of(graph.blocks.begin(),graph.blocks.end(),[](const ScalarRegion &b){return b.observes;});
            return !counted_only || (!has_call && !types);
        }
        return homes || code.back_edge || splits>=2 || cmovs>=2 ||
               (splits && !(types && types->typed(entry)));
    }

    Id add(Node n) {
        effects+=n.kind==Kind::Load || n.kind==Kind::Store || n.kind==Kind::Call;
        n.conditional=conditional!=0;
        nodes.push_back(n);
        return static_cast<Id>(nodes.size()-1);
    }
    Id literal(unsigned width,Mask value) {return add({Kind::Constant,width,pc,0,0,0,ZYDIS_MNEMONIC_INVALID,value&mask(width)});}
    bool constant(Id id,Mask n) const {return nodes[id].kind==Kind::Constant && nodes[id].value==n;}
    // Compare the bits actually consumed at a join. Low bits commute
    // with modular arithmetic, but e.g. a right shift needs the high
    // bits too. Loads, calls, loop phis and snapshots agree only by ID.
    // Bound both recursion and the work spent trying swapped operands.
    bool same_bits(Id a,Id b,unsigned bits,unsigned &fuel) const {
        if (!fuel || !a || !b) return false;
        --fuel;
        const auto &x=nodes[a],&y=nodes[b];
        if (x.width<bits || y.width<bits) return false;
        if (a==b) return true;
        const auto cast=[](Kind k) {return k==Kind::Truncate || k==Kind::Extend || k==Kind::Sign;};
        if (cast(x.kind) && nodes[x.a].width>=bits) return same_bits(x.a,b,bits,fuel);
        if (cast(y.kind) && nodes[y.a].width>=bits) return same_bits(a,y.a,bits,fuel);
        if (x.kind!=y.kind) return false;
        if (x.kind==Kind::Constant) return !((x.value^y.value)&mask(bits));
        if (x.op!=y.op || x.value!=y.value || x.inverted!=y.inverted) return false;
        bool swap=false;
        switch (x.kind) {
        case Kind::Extend: case Kind::Sign: case Kind::Divide: case Kind::Remainder:
            return x.width==y.width && nodes[x.a].width==nodes[y.a].width &&
                   same_bits(x.a,y.a,nodes[x.a].width,fuel);
        case Kind::Minimum: case Kind::Maximum:
            if (x.width!=y.width) return false;
            bits=x.width;
            swap=true;
            break;
        case Kind::Binary:
            switch (x.op) {
            case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_IMUL: case ZYDIS_MNEMONIC_AND:
            case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR: swap=true; break;
            case ZYDIS_MNEMONIC_SUB:break;
            case ZYDIS_MNEMONIC_SHL:
                // The decoder's effective count can differ for the same
                // immediate in a dword and a qword instruction.
                return nodes[x.b].kind==Kind::Constant && constant(y.b,nodes[x.b].value) &&
                       same_bits(x.a,y.a,bits,fuel);
            default:
                if (x.width!=y.width) return false;
                bits=x.width;
                break;
            }
            break;
        default:return false;
        }
        return (same_bits(x.a,y.a,bits,fuel) && same_bits(x.b,y.b,bits,fuel)) ||
               (swap && same_bits(x.a,y.b,bits,fuel) && same_bits(x.b,y.a,bits,fuel));
    }
    bool same_bits(Id a,Id b,unsigned bits) const {
        unsigned fuel=48;
        return same_bits(a,b,bits,fuel);
    }
    Id convert(Id id,unsigned bits,bool sign=false) {
        if (!id) return 0;
        const auto &v=nodes[id];
        if (v.width==bits) return id;
        if (v.kind==Kind::Constant) {
            auto value=v.value;
            if (sign && (value&bit(v.width-1))) value|=~mask(v.width);
            const auto result=literal(bits,value);
            if (folds) folds->link(result,id);
            return result;
        }
        if (bits<v.width) {
            if (v.kind==Kind::Insert) {
                const auto shift=v.value;
                const auto old=v.a,replacement=v.b;
                if (bits<=shift) return convert(old,bits);
                if (!shift && bits<=nodes[replacement].width) return convert(replacement,bits);
                const auto base=convert(old,bits);
                return add({Kind::Insert,bits,pc,base,replacement,0,ZYDIS_MNEMONIC_INVALID,shift});
            }
            if (v.kind==Kind::Extend || v.kind==Kind::Sign)
                return convert(v.a,bits,v.kind==Kind::Sign);
            if (v.kind==Kind::Select && same_bits(v.b,v.c,bits)) {
                reduced_join=true;
                return convert(nodes[v.b].width<=nodes[v.c].width ? v.b : v.c,bits);
            }
            if (v.kind==Kind::Binary && v.op==ZYDIS_MNEMONIC_AND && nodes[v.b].kind==Kind::Constant &&
                !(mask(bits)&~nodes[v.b].value)) return convert(v.a,bits);
        }
        return add({bits<v.width ? Kind::Truncate : sign ? Kind::Sign : Kind::Extend,bits,pc,id});
    }
    Id read(Id id,unsigned width) {
        if (!id || (nodes[id].width<width && nodes[id].width<32)) return 0;
        if (nodes[id].kind==Kind::Input) {
            const auto i=static_cast<unsigned>(nodes[id].value)-1;
            if (types && types->typed(entry) && width>types->parameter(entry,i).bits) return 0;
            if (width==32) {
                if (!low_args[i]) low_args[i]=convert(id,width);
                return low_args[i];
            }
        }
        return convert(id,width);
    }
    // Match reaching definitions, including phis, rather than comparing
    // register names or pretty-printed expressions. Two loads can never
    // supply an interchangeable dividend, even at identical addresses.
    struct Product {
        Id input=0;
        U32 multiplier=0;
    };
    Product unsigned_product(Id id) const {
        const auto &p=nodes[id];
        if (p.kind!=Kind::Binary || p.width!=64 || p.op!=ZYDIS_MNEMONIC_IMUL) return {};
        const bool left=nodes[p.a].kind==Kind::Constant;
        const auto &m=nodes[left ? p.a : p.b],&x=nodes[left ? p.b : p.a];
        if (m.kind!=Kind::Constant || m.value>UINT32_MAX || x.kind!=Kind::Extend ||
            x.width!=64 || nodes[x.a].width!=32) return {};
        return {x.a,static_cast<U32>(m.value)};
    }
    Product averaged_product(Id high,Id half) const {
        const auto &h=nodes[high],&b=nodes[half];
        if (h.kind!=Kind::Truncate || h.width!=32 || b.kind!=Kind::Binary ||
            b.op!=ZYDIS_MNEMONIC_SHR || b.width!=32 || !constant(b.b,1)) return {};
        const auto &shift=nodes[h.a],&gap=nodes[b.a];
        // Separate low-dword reads can have distinct truncate nodes.
        const auto &other=nodes[gap.b];
        if (shift.kind!=Kind::Binary || shift.width!=64 || shift.op!=ZYDIS_MNEMONIC_SHR ||
            !constant(shift.b,32) || gap.kind!=Kind::Binary || gap.op!=ZYDIS_MNEMONIC_SUB ||
            gap.width!=32 || other.kind!=Kind::Truncate || other.width!=32 || other.a!=h.a) return {};
        const auto p=unsigned_product(shift.a);
        return p.input==gap.a ? p : Product{};
    }
    Id unsigned_quotient(Id id,unsigned width,unsigned shift) {
        const auto &x=nodes[id];
        const bool average=width==32;
        Product p;
        if (average && x.op==ZYDIS_MNEMONIC_ADD) {
            p=averaged_product(x.a,x.b);
            if (!p.input) p=averaged_product(x.b,x.a);
        } else if (width==64 && shift>=32) p=unsigned_product(id);
        if (!p.input) return 0;
        unsigned pre=0;
        const auto &input=nodes[p.input];
        if (input.kind==Kind::Binary && input.op==ZYDIS_MNEMONIC_SHR &&
            nodes[input.b].kind==Kind::Constant && nodes[input.b].value<32) {
            pre=static_cast<unsigned>(nodes[input.b].value);
            p.input=input.a;
        }
        const auto d=unsigned_divisor(p.multiplier,shift,UINT32_MAX>>pre,average);
        if (!d) return 0;
        // The quotient fits 32 bits. Keep the actual wider result until
        // its consumer explicitly selects the low half.
        return convert(add({Kind::Divide,32,pc,p.input,0,0,ZYDIS_MNEMONIC_DIV,Mask(*d)<<pre}),width);
    }
    Id corrected_high(Id h,Id sign,bool add_sign,bool reverse) {
        const Id shifted=h;
        if (nodes[sign].kind==Kind::Truncate) sign=nodes[sign].a;
        const auto &correction=nodes[sign];
        if (correction.kind!=Kind::Binary || correction.op!=(add_sign ? ZYDIS_MNEMONIC_SHR : ZYDIS_MNEMONIC_SAR)
            || !constant(correction.b,correction.width-1)) return 0;
        unsigned extra=0;
        if (nodes[h].kind==Kind::Binary && nodes[h].op==ZYDIS_MNEMONIC_SAR) {
            if (nodes[nodes[h].b].kind!=Kind::Constant) return 0;
            extra=static_cast<unsigned>(nodes[nodes[h].b].value);
            h=nodes[h].a;
        }
        const Id before_shift=h;
        const bool adjusted=nodes[h].kind==Kind::Binary && nodes[h].op==ZYDIS_MNEMONIC_ADD;
        const auto high=[&](Id v) {
            const auto &n=nodes[v],&shift=nodes[n.a];
            return n.kind==Kind::Truncate && n.width==32 && shift.kind==Kind::Binary &&
                   (shift.op==ZYDIS_MNEMONIC_SAR || shift.op==ZYDIS_MNEMONIC_SHR);
        };
        Id adjustment=0;
        if (adjusted) {
            const bool left=high(nodes[h].a);
            adjustment=left ? nodes[h].b : nodes[h].a;
            h=left ? nodes[h].a : nodes[h].b;
        }
        if (!high(h)) return 0;
        const auto &shift=nodes[nodes[h].a];
        if (shift.width!=64 || nodes[shift.b].kind!=Kind::Constant) return 0;
        const auto count=static_cast<unsigned>(nodes[shift.b].value);
        if (count<32 || (count!=32 && adjusted) ||
            (shift.op!=ZYDIS_MNEMONIC_SAR && !(shift.op==ZYDIS_MNEMONIC_SHR && count==32))) return 0;
        const auto &p=nodes[shift.a];
        if (p.kind!=Kind::Binary || p.op!=ZYDIS_MNEMONIC_IMUL || nodes[p.a].kind!=Kind::Sign ||
            nodes[p.b].kind!=Kind::Constant) return 0;
        const Id input=nodes[p.a].a;
        if (nodes[input].width!=32 || (adjusted && adjustment!=input)) return 0;
        auto m=nodes[p.b].value;
        if (adjusted) {
            if (m<UINT64_MAX-INT32_MAX+1) return 0;
            m&=UINT32_MAX;
        } else if (m>INT32_MAX) return 0;
        // Clang may take the sign from the full positive product or
        // from the corrected high word, before or after its SAR. Both
        // have the dividend's sign. A negative product alone does not.
        const auto source=correction.a;
        if (source!=input && source!=before_shift && source!=shifted &&
            (adjusted || source!=shift.a)) return 0;
        const auto d=signed_high_divisor(m,count+extra,false);
        if (!d) return 0;
        return add({Kind::Divide,32,pc,input,0,0,reverse ? ZYDIS_MNEMONIC_SUB : ZYDIS_MNEMONIC_ADD,*d});
    }
    // Prove a modular multiple of a single quotient. Bound traversal even
    // if the same subexpression is reused by both operands at every level.
    bool multiple(Id id,Id input,Id &q,U32 &factor,unsigned &fuel) const {
        if (!fuel) return false;
        --fuel;
        const auto &v=nodes[id];
        if (v.width!=32) return false;
        if (v.kind==Kind::Divide && v.a==input && (!q || q==id)) {
            q=id;
            factor=v.op==ZYDIS_MNEMONIC_SUB ? UINT32_MAX : 1;
            return true;
        }
        if (v.kind!=Kind::Binary) return false;
        if (v.op==ZYDIS_MNEMONIC_SHL || v.op==ZYDIS_MNEMONIC_IMUL) {
            if (nodes[v.b].kind!=Kind::Constant || !multiple(v.a,input,q,factor,fuel)) return false;
            const auto k=static_cast<U32>(nodes[v.b].value);
            factor*=v.op==ZYDIS_MNEMONIC_SHL ? (1u<<k) : k;
            return true;
        }
        U32 rhs=0;
        if ((v.op!=ZYDIS_MNEMONIC_ADD && v.op!=ZYDIS_MNEMONIC_SUB) ||
            !multiple(v.a,input,q,factor,fuel) || !multiple(v.b,input,q,rhs,fuel)) return false;
        factor+=v.op==ZYDIS_MNEMONIC_SUB ? 0u-rhs : rhs;
        return true;
    }
    Id binary(Mn op,unsigned width,Id a,Id b) {
        if (!a || !b) return 0;
        const auto &x=nodes[a],&y=nodes[b];
        if (x.kind==Kind::Constant && y.kind==Kind::Constant) {
            if (auto value=fixed_width::fold(op,width,x.value,y.value)) {
                const auto result=literal(width,*value);
                if (folds) folds->link(result,a,b);
                return result;
            }
        }
        if (x.width==width && y.kind==Kind::Constant) {
            if (op==ZYDIS_MNEMONIC_AND && x.kind==Kind::Extend &&
                !(mask(nodes[x.a].width)&~y.value)) return a;
            if (x.kind==Kind::Binary && nodes[x.b].kind==Kind::Constant) {
                const auto n=nodes[x.b].value;
                if (op==ZYDIS_MNEMONIC_AND && ((x.op==ZYDIS_MNEMONIC_AND && !(n&~y.value)) ||
                    fixed_width::redundant_mask(x.op,width,n,y.value,false))) return a;
                if (x.op==ZYDIS_MNEMONIC_AND && fixed_width::redundant_mask(op,width,y.value,n,true))
                    return add({Kind::Binary,width,pc,x.a,b,0,op});
            }
        }
        if (constant(b,0) && (op==ZYDIS_MNEMONIC_ADD || op==ZYDIS_MNEMONIC_SUB || op==ZYDIS_MNEMONIC_OR ||
            op==ZYDIS_MNEMONIC_XOR || op==ZYDIS_MNEMONIC_SHL || op==ZYDIS_MNEMONIC_SHR || op==ZYDIS_MNEMONIC_SAR))
            return a;
        if ((op==ZYDIS_MNEMONIC_IMUL && constant(b,1)) || (op==ZYDIS_MNEMONIC_AND && constant(b,mask(width)))) return a;
        if ((op==ZYDIS_MNEMONIC_AND || op==ZYDIS_MNEMONIC_OR || op==ZYDIS_MNEMONIC_XOR ||
             op==ZYDIS_MNEMONIC_SUB || op==ZYDIS_MNEMONIC_ADD) && same_bits(a,b,width)) {
            if (op==ZYDIS_MNEMONIC_AND || op==ZYDIS_MNEMONIC_OR) return a;
            if (op==ZYDIS_MNEMONIC_XOR || op==ZYDIS_MNEMONIC_SUB) return literal(width,0);
            if (op==ZYDIS_MNEMONIC_ADD) return binary(ZYDIS_MNEMONIC_IMUL,width,a,literal(width,2));
        }
        if (op==ZYDIS_MNEMONIC_SHR && x.kind==Kind::Binary && y.kind==Kind::Constant &&
            y.value<width) {
            if (const auto div=unsigned_quotient(a,width,static_cast<unsigned>(y.value))) return div;
        }
        if (width==32 && (op==ZYDIS_MNEMONIC_SUB || op==ZYDIS_MNEMONIC_ADD)) {
            const bool plus=op==ZYDIS_MNEMONIC_ADD;
            if (const auto q=corrected_high(a,b,plus,false)) return q;
            if (const auto q=corrected_high(b,a,plus,!plus)) return q;
            Id q=0;
            U32 factor=0;
            unsigned fuel=24;
            if (!plus && multiple(b,a,q,factor,fuel) && factor==nodes[q].value)
                return add({Kind::Remainder,32,pc,a,0,0,nodes[q].op,factor});
        }
        return add({Kind::Binary,width,pc,a,b,0,op});
    }

    Id address(const ScalarScratch &s,const Operand &v,unsigned width) {
        const auto &m=v.mem;
        auto reg=[&](Reg r) {
            const auto i=reg_id(r);
            return i==none ? 0u : read(s.id[i],width);
        };
        if (m.base==ZYDIS_REGISTER_NONE && m.index==ZYDIS_REGISTER_NONE) return 0;
        Id base=0;
        if (m.base!=ZYDIS_REGISTER_NONE && !(base=reg(m.base))) return 0;
        if (m.index!=ZYDIS_REGISTER_NONE) {
            const auto index=reg(m.index);
            if (!index) return 0;
            if (m.index==m.base)
                base=binary(ZYDIS_MNEMONIC_IMUL,width,base,literal(width,m.scale+1));
            else {
                const auto scaled=binary(ZYDIS_MNEMONIC_IMUL,width,index,literal(width,m.scale));
                base=base ? binary(ZYDIS_MNEMONIC_ADD,width,base,scaled) : scaled;
            }
        }
        const auto d=m.disp.value;
        if (!d) return base;
        return binary(d<0 ? ZYDIS_MNEMONIC_SUB : ZYDIS_MNEMONIC_ADD,width,base,
                      literal(width,d<0 ? 0-static_cast<Mask>(d) : static_cast<Mask>(d)));
    }
    Id operand(const ScalarScratch &s,const Operand &v,unsigned width) {
        if (v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) return literal(width,v.imm.value.u);
        if (v.size!=8 && v.size!=16 && v.size!=32 && v.size!=64) return 0;
        const auto i=location(v);
        if (i<reg_count && fixed_width::byte_shift(v.reg.value)) {
            const auto old=s.id[i];
            if (nodes[old].kind==Kind::Insert && nodes[old].value==8) return nodes[old].b;
            const auto pair=read(old,16);
            return pair ? convert(binary(ZYDIS_MNEMONIC_SHR,16,pair,literal(16,8)),8) : 0;
        }
        if (i==discarded) return 0;
        if (i!=none) return read(s.id[i],v.size);
        if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
            v.mem.segment!=ZYDIS_REGISTER_DS || v.mem.base==ZYDIS_REGISTER_RBP ||
            v.mem.base==ZYDIS_REGISTER_RSP) return 0;
        const auto at=address(s,v,64);
        return at ? add({Kind::Load,v.size,pc,at}) : 0;
    }

    Id predicate(const ScalarScratch &s,Mn cc) {
        // A register BT defines only CF. A branch on that flag is a
        // test of the corresponding single-bit mask, not a signed test.
        if (s.condition==ZYDIS_MNEMONIC_BT) {
            if (!s.left || !s.right || (cc!=ZYDIS_MNEMONIC_JB && cc!=ZYDIS_MNEMONIC_JNB)) return 0;
            return add({Kind::Compare,1,pc,s.left,s.right,0,
                cc==ZYDIS_MNEMONIC_JB ? ZYDIS_MNEMONIC_JNZ : ZYDIS_MNEMONIC_JZ,ZYDIS_MNEMONIC_TEST});
        }
        // Arithmetic results establish ZF and SF just like TEST r,r.
        // Carry and overflow, including preserved carry on INC/DEC, do not.
        const bool arithmetic=s.condition==ZYDIS_MNEMONIC_INVALID;
        if (arithmetic && cc!=ZYDIS_MNEMONIC_JZ && cc!=ZYDIS_MNEMONIC_JNZ &&
            cc!=ZYDIS_MNEMONIC_JS && cc!=ZYDIS_MNEMONIC_JNS) return 0;
        const auto op=arithmetic ? ZYDIS_MNEMONIC_TEST : s.condition;
        if (!s.left || !s.right || !comparison_condition(op,cc,nodes[s.left].width,"a","b",
            nodes[s.right].kind==Kind::Constant ? std::optional<Mask>(nodes[s.right].value) : std::nullopt)) return 0;
        return add({Kind::Compare,1,pc,s.left,s.right,0,cc,static_cast<Mask>(op)});
    }
    Id select(Id cond,Id yes,Id no) {
        if (!yes || !no || !cond) return 0;
        if (yes==no) return yes;
        const auto identical=[&](Id result) {
            // A use before the join belongs to just one of the arms.
            if (folds && nodes[yes].kind==Kind::Constant && nodes[no].kind==Kind::Constant)
                folds->link(result,cond,result==yes ? no : yes,static_cast<Id>(nodes.size()));
            return result;
        };
        if (nodes[yes].width!=nodes[no].width) {
            if (std::min(nodes[yes].width,nodes[no].width)<32) return 0;
            // Widen at the assignment inside each arm. An Extend node
            // created after Join would not be available at Else.
            const auto wide=nodes[yes].width==64 ? yes : no;
            const auto low=wide==yes ? no : yes;
            if ((nodes[wide].kind==Kind::Extend && nodes[nodes[wide].a].width<=32 &&
                 same_bits(wide,low,32)) ||
                (nodes[low].kind==Kind::Constant && constant(wide,nodes[low].value))) return identical(wide);
            return add({Kind::Select,64,pc,cond,yes,no});
        }
        const auto width=nodes[yes].width;
        if (same_bits(yes,no,width)) return identical(yes);
        // A CMOV or a pure diamond can select one of the exact two
        // compared definitions. Never substitute a later read of memory.
        const auto &cmp=nodes[cond];
        if (cmp.op==ZYDIS_MNEMONIC_JZ || cmp.op==ZYDIS_MNEMONIC_JNZ) {
            // (x == y ? x : y) and (x == 0 ? 0 : x) have one
            // reaching value. A byte comparison proves no wider fact.
            const bool eq=(cmp.op==ZYDIS_MNEMONIC_JZ)!=cmp.inverted;
            const Id equal=eq ? yes : no,other=eq ? no : yes;
            if (cmp.value==ZYDIS_MNEMONIC_CMP &&
                ((same_bits(cmp.a,equal,width) && same_bits(cmp.b,other,width)) ||
                 (same_bits(cmp.b,equal,width) && same_bits(cmp.a,other,width)))) return other;
            if (cmp.value==ZYDIS_MNEMONIC_TEST && cmp.a==cmp.b && constant(equal,0) &&
                same_bits(cmp.a,other,width)) return other;
        }
        const bool forward=cmp.a==yes && cmp.b==no;
        if (cmp.kind==Kind::Compare && cmp.value==ZYDIS_MNEMONIC_CMP &&
            (forward || (cmp.a==no && cmp.b==yes))) {
            const bool less=cmp.op==ZYDIS_MNEMONIC_JB || cmp.op==ZYDIS_MNEMONIC_JBE ||
                            cmp.op==ZYDIS_MNEMONIC_JL || cmp.op==ZYDIS_MNEMONIC_JLE;
            const bool greater=cmp.op==ZYDIS_MNEMONIC_JNB || cmp.op==ZYDIS_MNEMONIC_JNBE ||
                               cmp.op==ZYDIS_MNEMONIC_JNL || cmp.op==ZYDIS_MNEMONIC_JNLE;
            if (less || greater) {
                const auto kind=(less==forward)!=cmp.inverted ? Kind::Minimum : Kind::Maximum;
                const bool sign=cmp.op==ZYDIS_MNEMONIC_JL || cmp.op==ZYDIS_MNEMONIC_JLE ||
                                cmp.op==ZYDIS_MNEMONIC_JNL || cmp.op==ZYDIS_MNEMONIC_JNLE;
                const bool swap=nodes[cmp.b].kind==Kind::LoopPhi;
                return add({kind,nodes[yes].width,pc,swap ? cmp.b : cmp.a,swap ? cmp.a : cmp.b,0,
                            ZYDIS_MNEMONIC_INVALID,sign});
            }
        }
        return add({Kind::Select,nodes[yes].width,pc,cond,yes,no});
    }

    bool call(ScalarScratch &s,const FunctionOp &op) {
        if ((conditional && !direct_calls && !guarded_loop) || !op.direct || op.linked() ||
            op.no_return || op.ins.length!=5 || code.ops.contains(*op.direct) ||
            op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || !op.ins.raw.imm[0].is_relative ||
            (image.has_entry() && *op.direct==image.pe.entry_rva)) return false;
        const auto *proof=callees.read(image,*op.direct,callee_work);
        if (!proof) return false;
        const bool direct=direct_calls || conditional;
        const bool simple=direct && proof->direct && proof->direct->inputs;
        if (!simple && (!proof->framed || (direct && (!homes || !proof->home_only)))) return false;
        const auto &effect=*(simple ? proof->direct : proof->framed);
        const auto &widths=effect.widths;
        const auto overwritten=effect.written;
        const auto result_bits=effect.result;
        if (!accepts_call_projection(image,code,entry,pc,*op.direct,widths)) return false;
        auto &args=calls.emplace_back(Arguments{*op.direct});
        for (unsigned i=0;i<arg_count() && widths[i];++i) {
            args.regs[i]=read(s.id[arg_regs()[i]],widths[i]);
            if (!args.regs[i]) return false;
        }
        for (Mask set=overwritten;set;set&=set-1) s.id[std::countr_zero(set)]=0;
        s.id[0]=add({Kind::Call,result_bits,pc,0,0,0,ZYDIS_MNEMONIC_INVALID,calls.size()-1});
        s.left=s.right=0;
        return true;
    }

    bool step(ScalarScratch &s,const FunctionOp &op) {
        if (dispatch) {
            if (const auto save=dispatch->saves.find(pc);save!=dispatch->saves.end()) {
                s.id[save->second]=0;
                return true;
            }
        }
        if (const auto *choice=dispatch ? dispatch->find(pc) : nullptr) {
            const auto selector=read(s.id[choice->selector],32);
            if (choice->passthrough && nodes[s.id[choice->output]].width!=choice->width) return false;
            const auto prior=choice->carried ? read(s.id[choice->output],choice->width) : 0;
            if (!selector || (choice->carried && !prior)) return false;
            for (auto set=choice->killed;set;set&=set-1) s.id[std::countr_zero(set)]=0;
            s.id[choice->output]=add({Kind::Lookup,choice->width,pc,selector,prior});
            s.left=s.right=0;
            s.condition=ZYDIS_MNEMONIC_INVALID;
            return true;
        }
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        const auto *v=op.ops;
        if (m==ZYDIS_MNEMONIC_NOP || saves.restores_slot(op)) return true;
        if (m==ZYDIS_MNEMONIC_CALL) return call(s,op);
        if (const auto ext=accumulator_extension(m);ext.source!=ZYDIS_REGISTER_NONE && !ext.high) {
            const auto a=read(s.id[0],ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64,ext.source));
            return (s.id[0]=convert(a,ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64,ext.destination),true))!=0;
        }
        if (!ins.operand_count_visible) return false;
        const unsigned w=v[0].size;
        if (w!=8 && w!=16 && w!=32 && w!=64) return false;
        if (m==ZYDIS_MNEMONIC_BT && ins.operand_count_visible==2 &&
            v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            s.left=operand(s,v[0],w);
            s.right=literal(w,bit(static_cast<unsigned>(v[1].imm.value.u)&(w-1)));
            s.condition=m;
            return s.left!=0;
        }
        if (m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST) {
            s.left=operand(s,v[0],w);
            s.right=operand(s,v[1],w);
            s.condition=m;
            return s.left && s.right;
        }
        const auto dest=location(v[0]);
        if (dest==none && m==ZYDIS_MNEMONIC_MOV && v[0].type==ZYDIS_OPERAND_TYPE_MEMORY &&
            v[0].mem.type==ZYDIS_MEMOP_TYPE_MEM && v[0].mem.segment==ZYDIS_REGISTER_DS) {
            const auto at=address(s,v[0],64),value=operand(s,v[1],w);
            if (!at || !value) return false;
            add({Kind::Store,w,pc,at,value});
            return true;
        }
        if (dest==none) return false;
        if (dest>=reg_count && storage.at(pc).address>0) {
            const auto pos=static_cast<unsigned>(storage.at(pc).address/8)-1;
            if (m!=ZYDIS_MNEMONIC_MOV || v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                reg_id(v[1].reg.value)!=win_args[pos] || !s.id[win_args[pos]] ||
                nodes[s.id[win_args[pos]]].kind!=Kind::Input ||
                nodes[s.id[win_args[pos]]].value!=pos+1) return false;
        }
        auto src=[&](unsigned i){return operand(s,v[i],w);};
        Id result=0;
        switch (m) {
        case ZYDIS_MNEMONIC_XCHG: {
            // Capture both old values before committing either write.
            // Memory XCHG is atomic and cannot become two ordinary copies.
            if (dest>=reg_count || w<32 || v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
            const auto other=reg_id(v[1].reg.value);
            if (other==none) return false;
            const auto left=read(s.id[dest],w),right=read(s.id[other],w);
            if (!left || !right) return false;
            s.id[dest]=right;
            s.id[other]=left;
            return true;
        }
        case ZYDIS_MNEMONIC_LEA:
            if (w==64 && v[1].mem.base==ZYDIS_REGISTER_RIP && v[1].mem.index==ZYDIS_REGISTER_NONE) {
                const auto target=xref::static_address(image,pc,ins,v[1]);
                if (!target || image.at(*target).empty()) return false;
                result=add({Kind::Address,64,pc,0,0,0,ZYDIS_MNEMONIC_INVALID,*target});
            } else result=address(s,v[1],w);
            break;
        case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVZX:
        case ZYDIS_MNEMONIC_MOVSX: case ZYDIS_MNEMONIC_MOVSXD:
            result=convert(src(1),w,m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD);
            break;
        case ZYDIS_MNEMONIC_INC: case ZYDIS_MNEMONIC_DEC:
            result=binary(m==ZYDIS_MNEMONIC_INC ? ZYDIS_MNEMONIC_ADD : ZYDIS_MNEMONIC_SUB,w,src(0),literal(w,1));
            s.left=s.right=0;
            break;
        case ZYDIS_MNEMONIC_ADC: case ZYDIS_MNEMONIC_SBB: {
            // After CMP, carry is unsigned borrow. ADC x,0 and SBB x,-1
            // count opposite outcomes. Their complements subtract one.
            // INC/DEC preserve CF, but the state no longer proves its origin.
            if (w<32 || s.condition!=ZYDIS_MNEMONIC_CMP || !s.left || !s.right ||
                v[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return false;
            const auto imm=v[1].imm.value.u&mask(w);
            if (imm && imm!=mask(w)) return false;
            // x < 1 is x == 0 for every unsigned operand width.
            // Create the literal before its consumer in the SSA order.
            const bool unit=constant(s.right,1);
            if (unit) s.right=literal(nodes[s.left].width,0);
            const auto pred=predicate(s,unit ? (imm ? ZYDIS_MNEMONIC_JNZ : ZYDIS_MNEMONIC_JZ) :
                                                (imm ? ZYDIS_MNEMONIC_JNB : ZYDIS_MNEMONIC_JB));
            if (!pred) return false;
            const bool inc=(m==ZYDIS_MNEMONIC_ADC)==(imm==0);
            result=binary(inc ? ZYDIS_MNEMONIC_ADD : ZYDIS_MNEMONIC_SUB,w,src(0),convert(pred,w));
            s.left=s.right=0;
            break;
        }
        case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_AND:
        case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR: case ZYDIS_MNEMONIC_IMUL:
        case ZYDIS_MNEMONIC_SHL: case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_SAR: {
            if (ins.operand_count_visible<2) return false;
            const unsigned i=ins.operand_count_visible-1;
            if ((m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) &&
                v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                v[0].reg.value==v[1].reg.value) result=literal(w,0);
            else {
                const auto a=src(i-1);
                Id b;
                if (m==ZYDIS_MNEMONIC_SHL || m==ZYDIS_MNEMONIC_SHR || m==ZYDIS_MNEMONIC_SAR) {
                    if (v[i].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return false;
                    const auto n=v[i].imm.value.u&(w==64 ? 63 : 31);
                    if (n>=w) return false;
                    b=literal(w,n);
                } else b=src(i);
                result=binary(m,w,a,b);
            }
            s.left=s.right=0;
            break;
        }
        default: {
            const auto cc=branch_for_select(m);
            if (cc==ZYDIS_MNEMONIC_INVALID || dest>=reg_count) return false;
            auto pred=predicate(s,cc);
            if (ins.meta.category==ZYDIS_CATEGORY_SETCC) {
                // A low byte write leaves the other bits intact. Only
                // a proven full zero makes it a zero-extended boolean.
                const auto old=s.id[dest];
                const bool low=!fixed_width::byte_shift(v[0].reg.value);
                result=convert(pred,low && nodes[old].width>=32 && constant(old,0) ? 32 : 8);
            }
            else if (ins.meta.category==ZYDIS_CATEGORY_CMOV && w>=32) result=select(pred,src(1),src(0));
            else return false;
        }}
        // Keep the last full-width write at its actual instruction.
        // SETcc AL preserves the other bytes. A prior zero already
        // proves a full boolean.
        if (&op==prior_accumulator) {
            if (!result || dest!=0 || nodes[result].width!=w) return false;
            if (byte_predicate && constant(result,0)) {
                prior_accumulator=nullptr;
                byte_predicate=false;
                if (homes) accessor=false;
            } else result=add({Kind::Accumulator,w,pc,result});
        }
        if (m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC || m==ZYDIS_MNEMONIC_ADD ||
            m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_OR ||
            m==ZYDIS_MNEMONIC_XOR) {
            s.left=s.right=result;
            s.condition=ZYDIS_MNEMONIC_INVALID;
        }
        // Flags belong to the written lane. A following wide consumer
        // sees the old high bits, including the upper byte around AH.
        // A first partial write gives no evidence for untouched bits.
        if (result && dest<reg_count && w<32 && nodes[result].width==w) {
            const auto shift=fixed_width::byte_shift(v[0].reg.value);
            const auto old=s.id[dest];
            if (shift && nodes[old].width<w+shift) return false;
            // A live-in ABI lane can be just scratch space. Do not
            // introduce another argument from bits left uninitialized
            // before the first narrow assignment, even around a loop.
            auto seed=old;
            while (seed && nodes[seed].kind==Kind::LoopPhi) seed=nodes[seed].a;
            const auto &origin=nodes[seed];
            const bool initialized=seed && (origin.kind!=Kind::Input ||
                (!types && origin.value && arg_regs()[origin.value-1]!=dest));
            if (nodes[old].width>w && initialized)
                result=add({Kind::Insert,nodes[old].width,pc,old,result,0,ZYDIS_MNEMONIC_INVALID,shift});
            else if (shift) return false;
        }
        if (dest<reg_count || storage.needed(pc)) s.id[dest]=result;
        return result!=0;
    }

    bool divide(ScalarScratch &s,const FunctionOp &op,unsigned extension) {
        const auto &ins=op.ins;
        const unsigned bits=ins.operand_width;
        const bool sign=ins.mnemonic==ZYDIS_MNEMONIC_IDIV;
        if (ins.operand_count_visible!=1 || op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            op.ops[0].size!=bits || (bits!=32 && bits!=64) || (sign && extension!=bits)) return false;
        const auto reg=reg_id(op.ops[0].reg.value);
        if (reg==none || reg==2 || (!sign && !constant(read(s.id[2],bits),0))) return false;
        const auto input=read(s.id[0],bits),d=read(s.id[reg],bits);
        if (!input || nodes[d].kind!=Kind::Constant) return false;
        const auto proof=safe_divisor(bits,nodes[d].value,sign);
        if (!proof) return false;
        const auto mode=sign ? (proof->negative ? ZYDIS_MNEMONIC_SUB : ZYDIS_MNEMONIC_ADD) : ZYDIS_MNEMONIC_DIV;
        s.id[0]=add({Kind::Divide,bits,pc,input,0,0,mode,proof->magnitude});
        s.id[2]=add({Kind::Remainder,bits,pc,input,0,0,mode,proof->magnitude});
        s.left=s.right=0;
        return true;
    }

    bool emit(ScalarScratch &s,unsigned index,Id &cond) {
        if (nodes.size()>node_budget()) return false;
        const auto &b=graph.blocks[index];
        for (auto it=b.first;it!=b.last;++it) {
            pc=it->first;
            const auto &op=it->second;
            const auto m=op.ins.mnemonic;
            if (m==ZYDIS_MNEMONIC_CDQ || m==ZYDIS_MNEMONIC_CQO) {
                // prepare() requires an adjacent divide in this block.
                ++it;
                pc=it->first;
                if (!divide(s,it->second,m==ZYDIS_MNEMONIC_CDQ ? 32u : 64u)) return false;
                continue;
            }
            if (m==ZYDIS_MNEMONIC_DIV || m==ZYDIS_MNEMONIC_IDIV) {
                if (!divide(s,op,0)) return false;
                continue;
            }
            if (op.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) break;
            if (op.ins.meta.category==ZYDIS_CATEGORY_COND_BR) {
                cond=predicate(s,op.ins.mnemonic);
                return cond!=0;
            }
            if (!step(s,op)) return false;
            if (register_only && final_rdx_write && pc==*final_rdx_write) {
                // RDX may also be a SysV return lane. Preserve the physical
                // value at its final writer, in the original event order.
                const auto high=read(s.id[2],64);
                if (!high) return false;
                add({Kind::Accumulator,64,pc,high,0,0,ZYDIS_MNEMONIC_INVALID,2});
            }
        }
        return true;
    }

    Id returned(const ScalarScratch &s) {
        if (byte_predicate) return read(s.id[0],8);
        if (prior_accumulator) return nodes[s.id[0]].kind==Kind::Accumulator ? s.id[0] : 0;
        if (!return_width && nodes[s.id[0]].kind==Kind::Insert) return 0;
        // A full EAX definition already supplies the zero-extended result.
        return read(s.id[0],return_width ? return_width : (nodes[s.id[0]].width==32 ? 32u : 64u));
    }

    Id guarded_result(Id cond,Id value) {
        const auto &cmp=nodes[cond];
        const auto bits=nodes[value].width;
        if (cmp.op==(cmp.inverted ? ZYDIS_MNEMONIC_JNZ : ZYDIS_MNEMONIC_JZ) &&
            same_bits(cmp.a,value,bits)) {
            if (cmp.value==ZYDIS_MNEMONIC_TEST && cmp.a==cmp.b) return literal(bits,0);
            if (cmp.value==ZYDIS_MNEMONIC_CMP && nodes[cmp.b].kind==Kind::Constant && nodes[cmp.b].value<1000)
                return convert(cmp.b,bits);
        }
        return value;
    }

    Id either(Id first,Id second) {
        const auto test=[&](const Node &n) -> std::optional<guard_range::Test> {
            if (n.kind!=Kind::Compare) return {};
            if (n.value==ZYDIS_MNEMONIC_CMP && nodes[n.b].kind==Kind::Constant)
                return guard_range::Test{n.op,nodes[n.b].value,n.inverted};
            if (n.value==ZYDIS_MNEMONIC_TEST && same_bits(n.a,n.b,nodes[n.a].width))
                return guard_range::Test{n.op,0,n.inverted};
            return {};
        };
        const auto p=test(nodes[first]),q=test(nodes[second]);
        const auto a=nodes[first].a,b=nodes[second].a;
        const auto width=nodes[a].width;
        if (p && q && width==nodes[b].width && same_bits(a,b,width)) {
            if (auto result=guard_range::merge(width,*p,*q,false)) {
                const auto k=literal(width,result->limit);
                return add({Kind::Compare,1,pc,a,k,0,result->branch,ZYDIS_MNEMONIC_CMP});
            }
        }
        return add({Kind::Either,1,pc,first,second});
    }

    // Drop extensions of a returned truth value. If both inputs were
    // widened in the same way, recover the relation at the load width.
    // Signed order on two zero extensions is unsigned order there.
    Id ordered_result(Id result) {
        if (physical_return() || storage.empty() || code.back_edge ||
            graph.exit!=1 || has_call || has_store || effects!=2 || code.has_targets) return result;
        auto id=result;
        while (nodes[id].kind==Kind::Extend) id=nodes[id].a;
        auto pred=nodes[id];
        if (pred.conditional || pred.kind!=Kind::Compare || pred.value!=ZYDIS_MNEMONIC_CMP) return result;
        const auto &left=nodes[pred.a],&right=nodes[pred.b];
        if (left.width!=right.width) return result;
        const bool widen=left.kind==right.kind && (left.kind==Kind::Extend || left.kind==Kind::Sign) &&
                         nodes[left.a].width==nodes[right.a].width && nodes[left.a].width>=8;
        const bool zero=widen && left.kind==Kind::Extend;
        if (widen) {
            pred.a=left.a;
            pred.b=right.a;
        }
        const auto &a=nodes[pred.a],&b=nodes[pred.b];
        if (a.kind!=Kind::Load || b.kind!=Kind::Load || a.ip==b.ip ||
            a.conditional || b.conditional) return result;
        const bool reverse=b.ip<a.ip;
        // Always write the first read on the left. Swapping operands
        // exchanges < and >, without negating an equality boundary.
        Mn lt=ZYDIS_MNEMONIC_JB,le=ZYDIS_MNEMONIC_JBE;
        Mn gt=ZYDIS_MNEMONIC_JNBE,ge=ZYDIS_MNEMONIC_JNB;
        if (!zero && (pred.op==ZYDIS_MNEMONIC_JL || pred.op==ZYDIS_MNEMONIC_JNL ||
                      pred.op==ZYDIS_MNEMONIC_JLE || pred.op==ZYDIS_MNEMONIC_JNLE)) {
            lt=ZYDIS_MNEMONIC_JL;
            le=ZYDIS_MNEMONIC_JLE;
            gt=ZYDIS_MNEMONIC_JNLE;
            ge=ZYDIS_MNEMONIC_JNL;
        }
        switch (pred.op) {
        case ZYDIS_MNEMONIC_JL: case ZYDIS_MNEMONIC_JB: pred.op=reverse ? gt : lt; break;
        case ZYDIS_MNEMONIC_JNL: case ZYDIS_MNEMONIC_JNB: pred.op=reverse ? le : ge; break;
        case ZYDIS_MNEMONIC_JLE: case ZYDIS_MNEMONIC_JBE: pred.op=reverse ? ge : le; break;
        case ZYDIS_MNEMONIC_JNLE: case ZYDIS_MNEMONIC_JNBE: pred.op=reverse ? lt : gt; break;
        case ZYDIS_MNEMONIC_JZ: case ZYDIS_MNEMONIC_JNZ: break;
        default: return result;
        }
        if (reverse) std::swap(pred.a,pred.b);
        paired=add(pred);
        return paired;
    }

    // Work backwards from observable results, control and memory effects.
    // Count uses once per live definition, including loop-carried uses.
    void live_values() {
        std::vector<Id> pending;
        auto mark=[&](Id id) { if (id && !nodes[id].uses++) pending.push_back(id); };
        for (Id i=1;i<nodes.size();++i) {
            switch (nodes[i].kind) {
            case Kind::Branch:
                if (branches[nodes[i].value].effects) mark(i);
                break;
            case Kind::End:
                if (nodes[i].a) mark(i);
                break;
            case Kind::Store: case Kind::Load: case Kind::Call: case Kind::Accumulator:
            case Kind::Return: case Kind::Guard: case Kind::Early:
                mark(i);
                break;
            default:break;
            }
        }
        while (!pending.empty()) {
            const auto id=pending.back();
            pending.pop_back();
            const auto &n=nodes[id];
            mark(n.a); mark(n.b); mark(n.c);
            if (n.kind==Kind::Call)
                for (auto arg:calls[n.value].regs) mark(arg);
        }
        // Arithmetic flags can represent TEST (x & mask),(x & mask).
        // When just this guard observes the result, use TEST x,mask.
        // Both inputs keep one live consumer, including an ordered load.
        if (graph.multi_exit && loops.empty() && !types) for (const auto &n:nodes) {
            if (n.kind!=Kind::Early) continue;
            auto &cmp=nodes[n.a];
            if (cmp.kind!=Kind::Compare || cmp.value!=ZYDIS_MNEMONIC_TEST || cmp.a!=cmp.b ||
                (cmp.op!=ZYDIS_MNEMONIC_JZ && cmp.op!=ZYDIS_MNEMONIC_JNZ)) continue;
            auto &value=nodes[cmp.a];
            if (value.uses==2 && value.kind==Kind::Binary && value.op==ZYDIS_MNEMONIC_AND &&
                nodes[value.b].kind==Kind::Constant) {
                cmp.a=value.a;
                cmp.b=value.b;
                value.uses=0;
            }
        }
    }
};

// Emit values and effects in the already scheduled execution order.
// The operand bindings do not depend on which arm was printed first.
// A physical block gets one scratch buffer. Entry values, phis and
// block outputs are immutable, indexed by their definition IDs.
struct ScalarEmitter {
    using Op=ScalarSchedule::Op;
    using Event=ScalarSchedule::Event;
    struct Point {
        ScalarFlags flags;
        U32 ip=0;
        Id test=0;
        unsigned index=0,first=0,mid=0;
        bool reverse=false;
    };
    ScalarNodes &g;
    const ScalarSchedule &program;
    ScalarScratch scratch;
    std::vector<Id> ids;
    std::vector<Point> points;
    bool pruned_arm=false;

    ScalarEmitter(ScalarNodes &nodes,const ScalarSchedule &plan)
        : g(nodes),program(plan),scratch(g.end()),ids(plan.values.size()),points(plan.events.size()) {}

    bool inputs() {
        for (unsigned i=0;i<g.arg_count();++i) {
            const auto bits=g.types && g.types->typed(g.entry) ? g.types->parameter(g.entry,i).bits : 64u;
            if (bits) ids[ScalarSchedule::initial(g.arg_regs()[i])]=g.add(
                {Kind::Input,64,g.entry,0,0,0,ZYDIS_MNEMONIC_INVALID,i+1});
        }
        if (g.saves.spilled) {
            g.pc=g.entry;
            for (unsigned i=0;i<g.storage.size();++i) {
                const auto &cell=g.storage[i];
                if (cell.address<8) continue;
                const auto arg=static_cast<unsigned>(cell.address/8)-1;
                const auto value=g.read(ids[ScalarSchedule::initial(win_args[arg])],cell.bits);
                if (!value) return false;
                ids[ScalarSchedule::initial(reg_count+i)]=value;
            }
        }
        return true;
    }

    void operands(const Event &e) {
        static_cast<ScalarFlags &>(scratch)=points[e.parents[0]].flags;
        std::fill_n(scratch.id.begin(),reg_count,0u);
        for (auto value:e.inputs) scratch.id[program.values[value].lane]=ids[value];
    }
    bool body(const Event &e,Point &out) {
        operands(e);
        if (!g.emit(scratch,e.part,out.test)) return false;
        out.ip=g.pc;
        if (e.reverse) {
            if (!out.test) return false;
            g.nodes[out.test].inverted=true;
        }
        if (e.op==Op::Either) {
            const auto &first=points[e.parents[0]];
            if (!first.test || !out.test) return false;
            g.pc=out.ip=first.ip;
            out.test=g.either(first.test,out.test);
        } else out.flags=scratch;
        for (auto id:e.outputs) ids[id]=scratch.id[program.values[id].lane];
        const auto &block=g.graph.blocks[e.part];
        // A checked but dead assignment used to produce a spare phi.
        // Keep the proof of a pure branch when every assigned value
        // dies before another block can consume it.
        if (g.conditional && block.writes && e.outputs.empty()) pruned_arm=true;
        for (auto lane:block.slot_reads) scratch.id[lane]=0;
        for (auto lane:block.slot_writes) scratch.id[lane]=0;
        return true;
    }

    void join(const Event &e,const Point &branch) {
        --g.conditional;
        g.pc=branch.ip;
        auto &region=g.branches[branch.index];
        region.effects=g.effects!=branch.first;
        region.then_effects=branch.mid!=branch.first;
        region.else_effects=branch.mid!=g.effects;
        g.add({Kind::Join,0,g.pc,0,0,0,ZYDIS_MNEMONIC_INVALID,branch.index});
        for (auto id:e.outputs) {
            const auto &merge=program.values[id];
            const auto a=ids[merge.first],b=ids[merge.second];
            if (a==b) {
                ids[id]=a;
                continue;
            }
            const auto previous=g.nodes.size();
            const auto value=g.select(branch.test,a,b);
            ids[id]=value;
            if (!value) continue;
            g.reduced_join|=value<previous && g.nodes[value].kind!=Kind::Constant;
            ++g.merges;
            if (value>=previous && g.nodes[value].kind==Kind::Select) region.phis.push_back(value);
        }
    }

    bool loop(const Event &e,Point &out) {
        if (g.conditional) {
            // A bypass of a single loop must remain a real branch.
            if (!g.dispatch || g.conditional!=1 || !g.loops.empty() || g.graph.multi_exit ||
                g.has_call || g.has_store) return false;
            ++g.effects;
        }
        const auto &head=g.graph.blocks[e.part];
        out.index=static_cast<unsigned>(g.loops.size());
        out.first=static_cast<unsigned>(g.nodes.size());
        auto &phis=g.loops.emplace_back().phis;
        Mask wide=0;
        for (auto region:head.loop) wide|=g.graph.blocks[region].wide;
        for (auto id:e.outputs) {
            const auto &merge=program.values[id];
            auto seed=ids[merge.first];
            if (!seed) continue;
            // A later wide induction step need not preserve the upper
            // zeros of a dword definition on the first iteration.
            if (merge.lane<reg_count && (wide&bit(merge.lane)) && g.nodes[seed].width==32)
                seed=g.convert(seed,64);
            const auto &old=g.nodes[seed];
            if (old.kind==Kind::Input && g.types && g.types->typed(g.entry) &&
                g.types->parameter(g.entry,static_cast<unsigned>(old.value)-1).bits<64) return false;
            ids[id]=g.add({Kind::LoopPhi,old.width,old.ip,seed});
            phis.push_back(ids[id]);
        }
        g.add({Kind::Begin,0,head.first->first,0,0,0,ZYDIS_MNEMONIC_INVALID,e.post_test});
        return true;
    }

    void end(const Event &e) {
        const auto &start=program.events[e.part];
        const auto &loop=points[e.part];
        const auto latch=g.graph.blocks[start.part].latch;
        g.pc=std::prev(g.graph.blocks[latch].last)->first;
        for (auto id:start.outputs) {
            const auto phi=ids[id];
            if (!phi) continue;
            const auto back=ids[program.values[id].second];
            const auto bits=g.nodes[phi].width;
            if (back && (g.nodes[back].width==bits || (bits==64 && g.nodes[back].width==32))) {
                const auto value=g.convert(back,bits);
                g.nodes[phi].b=value;
            }
        }
        Id test=0;
        if (start.post_test) {
            // The post-test and later uses see the simultaneous update.
            // Capture an old value only if it actually crosses this end.
            std::map<Id,Id> updates,copies;
            for (auto p:g.loops[loop.index].phis) if (g.nodes[p].b) updates.try_emplace(g.nodes[p].b,p);
            const auto after=[&](Id old) {
                const auto &v=g.nodes[old];
                if (old<loop.first || v.kind==Kind::Constant || v.kind==Kind::Address) return old;
                if (const auto it=updates.find(old);it!=updates.end()) return it->second;
                if (v.kind==Kind::Truncate || v.kind==Kind::Extend) {
                    if (v.a<loop.first) return old;
                    if (const auto it=updates.find(v.a);it!=updates.end()) return g.convert(it->second,v.width);
                }
                if (v.kind==Kind::Load || v.kind==Kind::Call) return old;
                auto &copy=copies[old];
                if (!copy) copy=g.add({Kind::Snapshot,v.width,v.ip,old});
                return copy;
            };
            auto pred=g.nodes[loop.test];
            pred.a=after(pred.a);
            pred.b=after(pred.b);
            pred.inverted=loop.reverse;
            std::vector<Id> live;
            for (auto i=e.part;i<start.partner;++i) for (auto id:program.events[i].outputs)
                if (program.values[id].last>start.partner) live.push_back(id);
            std::ranges::sort(live,{},[&](Id v){return program.values[v].lane;});
            for (auto id:live) ids[id]=after(ids[id]);
            test=g.add(pred);
        }
        g.add({Kind::End,0,g.pc,test,0,0,ZYDIS_MNEMONIC_INVALID,loop.index});
    }

    bool finish(const Event &e) {
        if (!g.dispatch && !g.register_only && !g.homes && g.loops.empty() && !g.merges &&
            g.cmovs<2 && !g.effects && (!pruned_arm || g.branches.empty() || g.storage.empty())) return false;
        operands(e);
        g.pc=g.code.ops.rbegin()->first;
        const auto result=g.returned(scratch);
        if (!result || (g.single_store_join && !g.reduced_join)) return false;
        auto out=g.ordered_result(result);
        if (g.report_pair) {
            if (g.graph.multi_exit || std::any_of(g.nodes.begin(),g.nodes.end(),
                [](const auto &n){return n.kind==Kind::Early;})) return false;
            const auto hi=g.read(scratch.id[2],64);
            if (!hi || g.nodes[out].width<32) return false;
            g.add({Kind::Accumulator,64,g.nodes[scratch.id[2]].ip,hi,0,0,ZYDIS_MNEMONIC_INVALID,2});
            out=g.add({Kind::Accumulator,g.nodes[out].width,g.nodes[out].ip,out});
        }
        g.add({Kind::Return,0,g.pc,out});
        return g.nodes.size()<=g.node_budget();
    }
    bool emit() {
        if (!inputs()) return false;
        for (unsigned i=1;i<program.events.size();++i) {
            const auto &e=program.events[i];
            auto &point=points[i];
            switch (e.op) {
            case Op::Body: case Op::Either:
                if (!body(e,point)) return false;
                break;
            case Op::Branch: case Op::Early: {
                const auto &origin=points[e.parents[0]];
                if (!origin.test) return false;
                point.ip=origin.ip;
                point.test=origin.test;
                g.nodes[point.test].inverted=e.reverse;
                if (e.op==Op::Branch) {
                    point.first=g.effects;
                    point.index=static_cast<unsigned>(g.branches.size());
                    auto &branch=g.branches.emplace_back();
                    branch.begin=g.add({Kind::Branch,0,point.ip,point.test,0,0,ZYDIS_MNEMONIC_INVALID,point.index});
                }
                ++g.conditional;
                break;
            }
            case Op::Else: {
                auto &branch=points[e.part];
                branch.mid=g.effects;
                g.add({Kind::Else,0,branch.ip,0,0,0,ZYDIS_MNEMONIC_INVALID,branch.index});
                break;
            }
            case Op::Join:
                join(e,points[e.part]);
                break;
            case Op::Leave: {
                const auto &branch=points[e.part];
                operands(e);
                const auto result=g.returned(scratch);
                if (!result) return false;
                --g.conditional;
                g.loop_return|=g.graph.blocks[program.events[e.part].part].escape!=none;
                g.effects+=g.conditional!=0;
                g.add({Kind::Early,0,branch.ip,branch.test,g.guarded_result(branch.test,result)});
                break;
            }
            case Op::Loop:
                if (!loop(e,point)) return false;
                break;
            case Op::Guard: {
                auto &head=points[e.part];
                const auto &origin=points[e.parents[0]];
                if (!origin.test) return false;
                head.test=origin.test;
                head.reverse=e.reverse;
                if (!program.events[e.part].post_test)
                    g.add({Kind::Guard,0,origin.ip,head.test,0,0,ZYDIS_MNEMONIC_INVALID,e.reverse});
                break;
            }
            case Op::End:end(e);break;
            case Op::Result:return !g.conditional && finish(e);
            default:return false;
            }
        }
        return false;
    }
};

bool scalar_bindings(ScalarNodes &g,unsigned width) {
    using Op=ScalarSchedule::Op;
    ScalarSchedule program;
    if (!g.graph.schedule(program,g.code.back_edge,!g.types && !g.has_call)) return false;
    const auto access=[&](const ScalarSchedule::Event &e,const auto &read,const auto &write) {
        if (e.op==Op::Result || e.op==Op::Leave) {
            read(0);
            if (e.op==Op::Result && g.report_pair) read(2);
            return;
        }
        if (e.op!=Op::Body && e.op!=Op::Either) return;
        const auto &block=g.graph.blocks[e.part];
        for (auto set=block.reads;set;set&=set-1) read(std::countr_zero(set));
        for (auto set=block.writes&mask(reg_count);set;set&=set-1) write(std::countr_zero(set));
        for (auto lane:block.slot_reads) read(lane);
        for (auto lane:block.slot_writes) write(lane);
    };
    if (!program.bind(g.end(),static_cast<unsigned>(g.code.ops.size()),access)) return false;
    g.return_width=width;
    return ScalarEmitter(g,program).emit();
}

// The scalar plan can inline both sides of a selection, or keep one
// value as a named assignment. Follow the value IDs that survived the
// chosen rendering. A named value owns its own reads; don't repeat its
// whole derivation at every use or follow a loop phi around the back edge.
struct ScalarRows {
    using Row=std::vector<U32>;
    using View=std::vector<Row>;
    const ScalarNodes &g;
    View full,compact;
    Row preceding;
    std::vector<bool> bound;
    std::vector<unsigned> seen;
    std::vector<Id> pending;
    unsigned stamp=0;

    explicit ScalarRows(const ScalarNodes &builder) : g(builder),bound(g.nodes.size()),seen(g.nodes.size()) {}
    void take(Row &into,Id root) {
        if (!root) return;
        ++stamp;
        pending.push_back(root);
        while (!pending.empty()) {
            const auto id=pending.back();
            pending.pop_back();
            if (seen[id]==stamp || (id!=root && bound[id])) continue;
            seen[id]=stamp;
            if (g.folds) g.folds->append(pending,id,root);
            const auto &n=g.nodes[id];
            if (n.kind==Kind::Input) continue;
            if (n.kind!=Kind::LoopPhi && n.kind!=Kind::Snapshot) into.push_back(n.ip);
            if (n.kind==Kind::Lookup) {
                const auto &covered=g.dispatch->selections.at(n.ip).covered;
                into.insert(into.end(),covered.begin(),covered.end());
            }
            if (n.a) pending.push_back(n.a);
            if (n.kind==Kind::LoopPhi) continue;
            if (n.b) pending.push_back(n.b);
            if (n.c) pending.push_back(n.c);
            if (n.kind==Kind::Call)
                for (auto v:g.calls[n.value].regs) if (v) pending.push_back(v);
        }
    }
    void line(Id value,Id named) {
        take(full.emplace_back(),value);
        if (named) bound[named]=true;
    }
    static void append(Row &out,const Row &in) { out.insert(out.end(),in.begin(),in.end()); }
    void combine(std::size_t first,std::size_t other) {
        append(full[first],full[other]);
        full.erase(full.begin()+other);
    }
    void loop_row(std::initializer_list<Id> ids) {
        auto &to=compact.emplace_back();
        for (auto id:ids) take(to,id);
    }
    static void publish(const View &input,NativeSourceMap &map) {
        for (const auto &r:input) {
            append(map.rvas,r);
            map.ends.push_back(static_cast<U32>(map.rvas.size()));
        }
    }
};

// Rendering is separate from value construction. Each materialized value
// retains an instruction address for paging and the assembly view.
struct Renderer {
    ScalarNodes &g;
    std::vector<NativeLine> rows;
    std::unique_ptr<ScalarRows> sources;
    std::vector<std::string> text;
    std::vector<unsigned char> unsigned_width;
    unsigned next=0,indent=0;
    std::string result;
    std::vector<Id> increments;
    std::vector<bool> deferred_read;

    static bool extremum(const Node &n) {return n.kind==Kind::Minimum || n.kind==Kind::Maximum;}
    std::string minmax(const Node &n) const {
        const bool sign=n.value!=0;
        const auto operand=[&](Id i) {
            if (!sign && !increments.empty() && increments[i]) return text[i];
            return wrap(n.width,low(i,n.width),sign);
        };
        auto expr=std::string(n.kind==Kind::Minimum ? "min(" : "max(")+operand(n.a)+", "+operand(n.b)+")";
        return sign ? wrap(n.width,expr) : expr;
    }

    static const char *compound(Mn op) {
        switch (op) {
        case ZYDIS_MNEMONIC_ADD:return "+=";
        case ZYDIS_MNEMONIC_SUB:return "-=";
        case ZYDIS_MNEMONIC_AND:return "&=";
        case ZYDIS_MNEMONIC_OR:return "|=";
        case ZYDIS_MNEMONIC_XOR:return "^=";
        case ZYDIS_MNEMONIC_IMUL:return "*=";
        default:return nullptr;
        }
    }

    // A tuple reads every old value before assigning any new one. Emit
    // ordinary updates only if every reader can run before its writer.
    // Cycles (including swaps) and compound dependencies keep the tuple.
    void plan_updates(Id end_node) {
        const auto &end=g.nodes[end_node];
        if (g.types) return;
        auto &loop=g.loops[end.value];
        std::vector<Id> pending;
        Id load=0,consumer=0;
        for (auto p:loop.phis) {
            const auto &phi=g.nodes[p];
            if (!phi.uses || phi.b==p) continue;
            const auto &v=g.nodes[phi.b];
            if (v.uses!=1 || v.width<32 || v.a!=p ||
                (!extremum(v) && (v.kind!=Kind::Binary || !compound(v.op)))) return;
            const auto &rhs=g.nodes[v.b];
            Id read=0;
            if (rhs.kind==Kind::Load) read=v.b;
            else if (rhs.kind==Kind::Extend && rhs.uses==1 && g.nodes[rhs.a].kind==Kind::Compare) {
                // A conditional count can consume a read in place. No
                // other loop variable may be hidden in the predicate.
                const auto &cmp=g.nodes[rhs.a];
                if (cmp.uses!=1) return;
                for (auto operand:{cmp.a,cmp.b}) {
                    if (g.nodes[operand].kind==Kind::Load && !read) read=operand;
                    else if (!argument(operand) && g.nodes[operand].kind!=Kind::Constant) return;
                }
            } else if (rhs.kind!=Kind::Constant && rhs.kind!=Kind::LoopPhi && !argument(v.b)) return;
            if (read) {
                if (load || g.nodes[read].conditional) return;
                load=read;
                consumer=p;
            }
            pending.push_back(p);
        }
        if (pending.size()<2 || (!end.a && !load)) return;
        if (load) std::iter_swap(pending.begin(),std::find(pending.begin(),pending.end(),consumer));
        std::vector<Id> order;
        while (!pending.empty()) {
            const auto next=std::find_if(pending.begin(),pending.end(),[&](Id p) {
                return std::none_of(pending.begin(),pending.end(),[&](Id reader) {
                    return reader!=p && g.nodes[g.nodes[reader].b].b==p;
                });
            });
            if (next==pending.end()) return;
            order.push_back(*next);
            pending.erase(next);
        }
        loop.order=std::move(order);
        for (auto p:loop.order) increments[p]=g.nodes[g.nodes[p].b].b;
        // A last, single-use load can be the first update's operand. No
        // earlier write, call, branch or second load may pass it.
        if (load && loop.order.front()==consumer && g.nodes[load].uses==2 &&
            std::all_of(g.nodes.begin()+load+1,g.nodes.begin()+end_node,[](const Node &v) {
                return v.kind==Kind::Constant || v.kind==Kind::Binary || v.kind==Kind::Compare ||
                    v.kind==Kind::Extend || v.kind==Kind::Truncate || extremum(v) ||
                    (v.kind==Kind::Snapshot && !v.uses);
            })) deferred_read[load]=true;
    }

    // A counted view is optional. Keep the original rows for decompile
    // and record the exact rows to replace, independent of their spelling.
    struct CountedLoop {
        Id guard=0,count=0,counter=0;
        U32 skipped=0;
        std::size_t check=none,init=none,open=none,update=none,close=none;
        std::string preceding_checks;
        bool indexed=false;
    } repeat;

    static bool equality(const Node &test,bool equal) {
        return test.kind==Kind::Compare &&
            test.op==((equal!=test.inverted) ? ZYDIS_MNEMONIC_JZ : ZYDIS_MNEMONIC_JNZ);
    }
    // Prove that the first hit on the end pointer is after exactly N
    // increments. Both N and the stride fit in 32 bits, so no earlier
    // offset can coincide modulo 2^64, even if the base wraps.
    bool end_pointer(Id limit,Id base,Id count,Mask stride,Mask skipped) const {
        const auto &v=g.nodes;
        if (v[count].width!=32 || !stride || stride>UINT32_MAX) return false;
        const auto plus=[&](Id id) {
            return v[id].kind==Kind::Binary && v[id].width==64 && v[id].op==ZYDIS_MNEMONIC_ADD;
        };
        if (skipped) {
            if (!plus(base) || !g.constant(v[base].b,skipped*stride)) return false;
            base=v[base].a;
        }
        if (!plus(limit)) return false;
        Mask adjust=0;
        const auto &displacement=v[v[limit].b];
        if (displacement.kind==Kind::Constant) {
            if (displacement.value%stride) return false;
            adjust=displacement.value/stride;
            if (adjust>skipped+1) return false;
            limit=v[limit].a;
        }
        if (!plus(limit) || v[limit].a!=base) return false;
        Id index=v[limit].b;
        if (stride!=1) {
            const auto &scale=v[index];
            if (scale.kind!=Kind::Binary || scale.width!=64 ||
                !((scale.op==ZYDIS_MNEMONIC_IMUL && g.constant(scale.b,stride)) ||
                  (scale.op==ZYDIS_MNEMONIC_SHL && std::has_single_bit(stride) &&
                   g.constant(scale.b,std::countr_zero(stride))))) return false;
            index=scale.a;
        }
        if (v[index].kind!=Kind::Extend || v[index].width!=64) return false;
        const auto size=v[index].a;
        if (!adjust) return size==count;
        // base + zext(N-k)*stride + k*stride. An earlier range proof
        // ensures k<=N whenever this end pointer is actually computed.
        const auto &last=v[size];
        return last.kind==Kind::Binary && last.width==32 && last.a==count &&
            ((last.op==ZYDIS_MNEMONIC_SUB && g.constant(last.b,adjust)) ||
             (last.op==ZYDIS_MNEMONIC_ADD && g.constant(last.b,(0-adjust)&UINT32_MAX)));
    }
    bool excluded_prefix(Id gate,Id count,Mask skipped) const {
        if (!skipped) return true;
        Mask lower=0;
        const auto &v=g.nodes;
        // A bypass inside a conditional arm says nothing on its sibling.
        for (Id i=1;i<gate;++i) if (v[i].kind==Kind::Early && !v[i].conditional) {
            const auto &c=v[v[i].a];
            if (c.kind!=Kind::Compare || c.a!=count) continue;
            if (c.value==ZYDIS_MNEMONIC_TEST && c.b==count && !lower && equality(c,true)) ++lower;
            if (c.value==ZYDIS_MNEMONIC_CMP && v[c.b].kind==Kind::Constant) {
                const auto k=v[c.b].value;
                if (k==lower && equality(c,true)) ++lower;
                if (c.op==(c.inverted ? ZYDIS_MNEMONIC_JNB : ZYDIS_MNEMONIC_JB)) lower=std::max(lower,k);
                if (c.op==(c.inverted ? ZYDIS_MNEMONIC_JNBE : ZYDIS_MNEMONIC_JBE)) lower=std::max(lower,k+1);
            }
            if (lower>=skipped) return true;
        }
        return false;
    }
    bool argument(Id id) const {
        const auto &v=g.nodes[id];
        return v.kind==Kind::Input ||
            (v.kind==Kind::Truncate && v.width==32 && g.nodes[v.a].kind==Kind::Input);
    }
    // For a top-tested array reduction move the live index into a for
    // header. Unlike the latch case, zero trips need no separate bypass.
    void plan_index(Id end) {
        const auto &v=g.nodes;
        for (Id i=1;i<end;++i) if (v[i].kind==Kind::Guard) {
            const auto &test=v[v[i].a];
            if (test.kind!=Kind::Compare || test.value!=ZYDIS_MNEMONIC_CMP) return;
            const bool reverse=v[test.b].kind==Kind::LoopPhi;
            const auto p=reverse ? test.b : test.a,limit=reverse ? test.a : test.b;
            const auto &phi=v[p];
            const bool flip=test.inverted!=(v[i].value!=0);
            const auto op=reverse ? (flip ? ZYDIS_MNEMONIC_JBE : ZYDIS_MNEMONIC_JNBE) :
                                    (flip ? ZYDIS_MNEMONIC_JNB : ZYDIS_MNEMONIC_JB);
            const bool unequal=test.op==(flip ? ZYDIS_MNEMONIC_JZ : ZYDIS_MNEMONIC_JNZ);
            const auto &step=v[phi.b];
            if (phi.kind!=Kind::LoopPhi || phi.width!=v[limit].width ||
                (test.op!=op && !(unequal && g.constant(phi.a,0))) || p==v.back().a ||
                !argument(limit) || v[phi.a].kind!=Kind::Constant || step.kind!=Kind::Binary ||
                step.a!=p || step.op!=ZYDIS_MNEMONIC_ADD || !g.constant(step.b,1)) return;
            if (!increments[p]) {
                // Even when a conditional reduction still needs a tuple,
                // a pure index update can run after every old-index read.
                auto &loop=g.loops[v[end].value];
                if (!loop.order.empty() || step.uses!=1 || g.has_call ||
                    std::none_of(v.begin()+i+1,v.begin()+end,[](const Node &n){return n.kind==Kind::Load;}))
                    return;
                loop.order.push_back(p);
                increments[p]=step.b;
            }
            repeat.count=limit;
            repeat.counter=p;
            repeat.indexed=true;
            return;
        }
    }
    void plan_repeat(Id end) {
        const auto &v=g.nodes;
        if (g.types || g.image.project || g.loops.size()!=1) return;
        const auto &result=v[v.back().a];
        if (result.kind!=Kind::LoopPhi) return;
        for (auto i=end+1;i+1<v.size();++i) if (v[i].uses) return;
        if (!v[end].a) return plan_index(end);
        const auto &test=v[v[end].a];
        if (test.kind!=Kind::Compare || test.value!=ZYDIS_MNEMONIC_CMP) return;
        // A zero-trip iteration must produce the same value as the bypass
        // and must not expose a load, store or call from the preheader.
        Id gate=0;
        for (Id i=1;i<end;++i) {
            const auto k=v[i].kind;
            if (k==Kind::Begin) break;
            if (k==Kind::Early) gate=i;
            if (k==Kind::Load || k==Kind::Store || k==Kind::Call ||
                k==Kind::Branch || k==Kind::Else || k==Kind::Join) gate=0;
        }
        if (!gate || (v[gate].b!=result.a && !(v[result.a].kind==Kind::Constant &&
            g.constant(v[gate].b,v[result.a].value)))) return;
        const auto &zero=v[v[gate].a];
        const auto count=zero.a;
        if (!argument(count) || !equality(zero,true)) return;
        Mask skipped=0;
        if (zero.value==ZYDIS_MNEMONIC_CMP && v[zero.b].kind==Kind::Constant)
            skipped=v[zero.b].value;
        else if (zero.value!=ZYDIS_MNEMONIC_TEST || count!=zero.b) return;
        if (skipped>=UINT32_MAX || !excluded_prefix(gate,count,skipped)) return;
        auto induction=[&](Id id) {
            if (v[id].kind==Kind::Truncate && v[id].width==32) id=v[id].a;
            return v[id].kind==Kind::LoopPhi ? id : 0u;
        };
        const bool reverse=!induction(test.a);
        const auto p=induction(reverse ? test.b : test.a);
        const auto limit=reverse ? test.a : test.b;
        const auto &phi=v[p];
        const auto &step=v[phi.b];
        if (!p || step.kind!=Kind::Binary ||
            step.op!=ZYDIS_MNEMONIC_ADD || step.a!=p || v[step.b].kind!=Kind::Constant) return;
        const auto stride=v[step.b].value;
        const bool same_limit=limit==count ||
            (v[limit].kind==Kind::Extend && v[limit].a==count && v[limit].width==phi.width);
        if (same_limit && stride==1 && g.constant(phi.a,skipped)) {
            // The bypass proves count > skipped. The first failing
            // unsigned < or != is exactly count, before a low dword
            // could ever wrap, even with a wide induction variable.
            const auto less=reverse ? (test.inverted ? ZYDIS_MNEMONIC_JBE : ZYDIS_MNEMONIC_JNBE) :
                                      (test.inverted ? ZYDIS_MNEMONIC_JNB : ZYDIS_MNEMONIC_JB);
            if (!equality(test,false) && test.op!=less) return;
            // Elide only a counter with no live reader except the update
            // and latch. An index used by the body stays visible.
            if (increments[p] && phi.uses==2 && step.uses==1) repeat.counter=p;
            else if (p!=v.back().a && phi.width==64 && v[count].width==32 && step.uses==1) {
                auto &loop=g.loops[v[end].value];
                if (!increments[p] && loop.order.empty()) {
                    loop.order.push_back(p);
                    increments[p]=step.b;
                }
                if (increments[p]) {
                    repeat.counter=p;
                    repeat.indexed=true;
                }
            }
        } else if (!equality(test,false) || phi.width!=64 || v[limit].width!=64 ||
                   !end_pointer(limit,phi.a,count,stride,skipped)) return;
        repeat.guard=gate;
        repeat.count=count;
        repeat.skipped=static_cast<U32>(skipped);
    }
    // An element test may be the header and the length test the latch.
    // Reorder the two only for an exact scan of [0,n): one indexed
    // observation per iteration, return the current index on a match,
    // return the same n both on exhaustion and on the empty path.
    void compact_search(std::vector<NativeLine> &out) {
        if (g.types || g.image.project || !g.loop_return || g.loops.size()!=1) return;
        const auto &v=g.nodes;
        Id empty=0,begin=0,load=0,guard=0,done=0,end=0;
        for (Id i=1;i<v.size();++i) {
            switch (v[i].kind) {
            case Kind::Early:
                if (!begin && !empty) empty=i;
                else if (guard && !done && !end) done=i;
                else return;
                break;
            case Kind::Begin:if (!empty || v[i].value) return;begin=i;break;
            case Kind::Load:if (load || !begin || guard) return;load=i;break;
            case Kind::Guard:if (!load || guard) return;guard=i;break;
            case Kind::End:if (!done || v[i].a) return;end=i;break;
            case Kind::Store:case Kind::Call:case Kind::Branch:return;
            default:break;
            }
        }
        if (!end) return;
        const auto &zero=v[v[empty].a],&last=v[v[done].a],&match=v[v[guard].a];
        const auto count=zero.a;
        if (!argument(count) || v[count].width!=32 || !equality(zero,true) ||
            !(zero.value==ZYDIS_MNEMONIC_TEST ? zero.b==count : g.constant(zero.b,0)) ||
            (v[empty].b!=count && !g.constant(v[empty].b,0)) || v[done].b!=count ||
            !equality(last,true) || last.value!=ZYDIS_MNEMONIC_CMP) return;
        const auto ret=v.back().a;
        const auto p=v[ret].kind==Kind::Truncate && v[ret].width==32 ? v[ret].a : ret;
        const auto &phi=v[p],&step=v[phi.b];
        if (phi.kind!=Kind::LoopPhi || phi.width!=64 || !g.constant(phi.a,0) ||
            step.kind!=Kind::Binary || step.op!=ZYDIS_MNEMONIC_ADD || step.a!=p || !g.constant(step.b,1)) return;
        const auto limit=last.a==phi.b ? last.b : last.a;
        if ((last.a!=phi.b && last.b!=phi.b) || v[limit].kind!=Kind::Extend || v[limit].a!=count) return;
        const auto &addr=v[v[load].a];
        if (addr.kind!=Kind::Binary || addr.op!=ZYDIS_MNEMONIC_ADD || addr.width!=64 ||
            v[addr.a].kind!=Kind::Input) return;
        const auto &index=v[addr.b];
        if (addr.b!=p && !(index.kind==Kind::Binary && index.op==ZYDIS_MNEMONIC_IMUL &&
            index.a==p && v[index.b].kind==Kind::Constant)) return;
        if (match.kind!=Kind::Compare || match.a!=load || (match.b==load && match.value!=ZYDIS_MNEMONIC_TEST) ||
            (match.b!=load && !argument(match.b) && v[match.b].kind!=Kind::Constant)) return;
        // Re-render just this predicate, substituting its one memory
        // operand. The detailed page keeps its separate load and guard.
        auto at=text[addr.a]+"+"+text[p];
        if (addr.b!=p) at+="*"+text[index.b];
        auto old=std::exchange(text[load],"mem"+std::to_string(v[load].width)+"["+at+"]");
        auto found=comparison(match,!v[guard].value);
        text[load]=std::move(old);
        if (!found) return;
        const auto &i=text[p];
        out.push_back({v[empty].ip,"for (u64 "+i+"=0; "+i+"<"+text[count]+"; "+i+"++) {"});
        out.push_back({v[guard].ip," if "+*found+" return "+text[ret]});
        out.push_back({v[done].ip,"}"});
        out.push_back({v.back().ip,"return "+text[count]});
        if (sources) {
            sources->loop_row({empty,phi.b,done});
            sources->loop_row({load,guard});
            sources->compact.emplace_back();
            sources->loop_row({static_cast<Id>(v.size()-1)});
        }
    }

    // A min/max reduction can start with the first element, then use
    // either an increment-before-test index or pairs of adjacent loads.
    // Prove the sequence of observed addresses, not just the final value.
    void compact_extremum(std::vector<NativeLine> &out) const {
        if (g.types || g.image.project || g.loops.size()!=1 || g.has_call) return;
        const auto &v=g.nodes;
        const auto result=v.back().a;
        const auto &phi=v[result],&op=v[phi.b];
        if (phi.kind!=Kind::LoopPhi || !extremum(op) || (phi.width!=32 && phi.width!=64)) return;
        const auto stride=phi.width/8;
        const auto fold=[&](Id id,Id a,Id b) {
            const auto &x=v[id];
            return x.kind==op.kind && x.value==op.value && x.width==phi.width &&
                ((x.a==a && x.b==b) || (x.a==b && x.b==a));
        };
        const auto plus=[&](Id id,Id a,unsigned k) {
            return v[id].kind==Kind::Binary && v[id].op==ZYDIS_MNEMONIC_ADD && v[id].width==64 &&
                   v[id].a==a && g.constant(v[id].b,k);
        };
        Id begin=0,guard=0,end=0,arm=0,other=0,join=0,one=0,two=0;
        std::array<Id,4> loads{};
        unsigned n=0;
        for (Id i=1;i<v.size();++i) {
            switch (v[i].kind) {
            case Kind::Load:
                if (n==loads.size() || v[i].width!=phi.width) return;
                loads[n++]=i;
                break;
            case Kind::Early:
                if (!n) break; // unchanged prefix
                if (n==1 && !one && !arm) one=i;
                else if (n==2 && arm && !join && !two) two=i;
                else return;
                break;
            case Kind::Store:return;
            case Kind::Branch:if (arm || !one) return;arm=i;break;
            case Kind::Else:other=i;break;
            case Kind::Join:join=i;break;
            case Kind::Begin:begin=i;break;
            case Kind::Guard:guard=i;break;
            case Kind::End:end=i;break;
            default:break;
            }
        }
        const auto [seed,second,third,fourth]=loads;
        const auto base=v[seed].a;
        if (!begin || !end || n<2 || v[base].kind!=Kind::Input || v[seed].conditional ||
            seed>=begin || v[loads[n-1]].conditional) return;
        Id count=0,head=0,body=0;
        if (n==2 && !one && !arm && phi.a==seed && begin<guard && guard<second && second<end &&
            fold(phi.b,result,second)) {
            const auto &addr=v[v[second].a],&scale=v[addr.b],&step=v[scale.a],&idx=v[step.a];
            if (addr.kind!=Kind::Binary || addr.op!=ZYDIS_MNEMONIC_ADD || addr.a!=base ||
                scale.kind!=Kind::Binary || scale.op!=ZYDIS_MNEMONIC_IMUL || !g.constant(scale.b,stride) ||
                idx.kind!=Kind::LoopPhi || !g.constant(idx.a,0) || idx.b!=scale.a ||
                !plus(scale.a,step.a,1)) return;
            const auto &test=v[v[guard].a];
            if (test.kind!=Kind::Compare || test.value!=ZYDIS_MNEMONIC_CMP) return;
            const bool reverse=v[test.b].kind==Kind::Truncate && v[test.b].a==idx.b;
            const auto &low=v[reverse ? test.b : test.a];
            const bool flip=test.inverted!=(v[guard].value!=0);
            if (low.kind!=Kind::Truncate || low.width!=32 || low.a!=idx.b ||
                test.op!=(reverse ? (flip ? ZYDIS_MNEMONIC_JBE : ZYDIS_MNEMONIC_JNBE) :
                                    (flip ? ZYDIS_MNEMONIC_JNB : ZYDIS_MNEMONIC_JB))) return;
            count=reverse ? test.a : test.b;
            head=guard;
            body=second;
        } else if (n==4 && one && two && !guard && arm<second && second<two &&
                   two<join && join<begin && begin<third && fourth<end) {
            const auto &first_exit=v[v[one].a],&last=v[v[end].a],&short_exit=v[v[two].a];
            count=first_exit.a;
            if (!equality(first_exit,true) || first_exit.value!=ZYDIS_MNEMONIC_CMP ||
                !g.constant(first_exit.b,1) || v[one].b!=seed || !excluded_prefix(seed,count,1) ||
                !equality(last,false) || last.value!=ZYDIS_MNEMONIC_CMP ||
                !equality(short_exit,true) || short_exit.value!=ZYDIS_MNEMONIC_CMP) return;
            const auto ptr=v[third].a,limit=last.a==ptr ? last.b : last.a;
            const auto &cursor=v[ptr],&start=v[cursor.a],&init=v[phi.a];
            const auto p1=v[second].a,p2=short_exit.a==limit ? short_exit.b : short_exit.a;
            if ((last.a!=ptr && last.b!=ptr) || (short_exit.a!=limit && short_exit.b!=limit) ||
                cursor.kind!=Kind::LoopPhi || !plus(cursor.b,ptr,2*stride) ||
                !plus(p1,base,stride) || !plus(p2,base,2*stride) || !plus(v[fourth].a,ptr,stride) ||
                !end_pointer(limit,p1,count,stride,1)) return;
            const bool taken=second<other;
            if ((two<other)!=taken || init.kind!=Kind::Select || start.kind!=Kind::Select ||
                init.a!=v[arm].a || start.a!=init.a || (taken ? init.c : init.b)!=seed ||
                (taken ? init.b : init.c)!=v[two].b || (taken ? start.b : start.c)!=p2 ||
                (taken ? start.c : start.b)!=p1 || !fold(v[two].b,seed,second)) return;
            const auto inner=op.a==fourth ? op.b : op.a;
            if (!fold(phi.b,inner,fourth) || !fold(inner,result,third)) return;
            // Peel exactly when the remaining byte span has the
            // element-size bit set, leaving a nonempty even suffix or
            // returning immediately at p2 == limit.
            const auto &test=v[init.a],&bits=v[test.a];
            if (!equality(test,!taken) || test.value!=ZYDIS_MNEMONIC_TEST || test.a!=test.b ||
                bits.kind!=Kind::Binary || bits.op!=ZYDIS_MNEMONIC_AND || !g.constant(bits.b,stride)) return;
            const auto &diff=v[v[bits.a].kind==Kind::Truncate ? v[bits.a].a : bits.a];
            if (diff.kind!=Kind::Binary || diff.op!=ZYDIS_MNEMONIC_SUB || diff.a!=limit || diff.b!=p1) return;
            head=one;
            body=third;
        } else return;
        if (!argument(count) || v[count].width!=32) return;
        const auto first=std::find_if(rows.begin(),rows.end(),[&](const auto &r){return r.rva==v[seed].ip;});
        if (first==rows.end() || !first->text.starts_with(text[seed]+"=")) return;
        out.assign(rows.begin(),first);
        const auto &a=text[seed];
        const auto bits=std::to_string(phi.width);
        out.push_back({v[seed].ip,"u"+bits+" "+first->text});
        out.push_back({v[head].ip,"for (u64 i=1; i<"+text[count]+"; i++) {"});
        const auto read="mem"+bits+"["+text[base]+"+i*"+std::to_string(stride)+"]";
        const std::string name=op.kind==Kind::Minimum ? "min" : "max";
        auto rhs=name+"("+a+", "+read+")";
        if (op.value) rhs=wrap(phi.width,name+"("+wrap(phi.width,a,true)+", "+wrap(phi.width,read,true)+")");
        out.push_back({v[body].ip," "+a+"="+rhs});
        out.push_back({v[end].ip,"}"});
        out.push_back({v.back().ip,"return "+a});
        if (sources) {
            sources->loop_row({seed});
            sources->loop_row({head,guard,one,two,end});
            sources->loop_row({body,second,third,fourth,phi.b});
            sources->compact.emplace_back();
            sources->loop_row({static_cast<Id>(v.size()-1)});
        }
    }

    void compact(std::vector<NativeLine> &out) {
        if (terminal.phi && terminal.end+1==rows.size() && !terminal.assignments.empty()) {
            out.assign(rows.begin(),std::prev(rows.end()));
            if (sources) {
                auto &s=*sources;
                s.compact.assign(s.full.begin(),std::prev(s.full.end()));
                for (const auto &[i,level]:terminal.assignments)
                    s.compact[i].push_back(g.nodes.back().ip);
            }
            for (const auto &[i,level]:terminal.assignments)
                out[i].text.replace(level,text[terminal.phi].size()+3,"return ");
            return;
        }
        const auto &r=repeat;
        if (!r.count) {
            if (g.loop_return) compact_search(out);
            else compact_extremum(out);
            return;
        }
        if ((r.guard && r.check>=r.open) || r.close>=rows.size() ||
            (r.counter && (r.init>=r.open || r.update>=r.close))) return;
        auto header="repeat "+text[r.count]+" {";
        if (r.skipped) header="repeat ("+text[r.count]+"-"+std::to_string(r.skipped)+") {";
        if (r.indexed) {
            const auto &index=text[r.counter];
            header="for ("+rows[r.init].text+"; "+index+"<"+text[r.count]+"; "+index+"++) {";
        }
        out.reserve(rows.size()-unsigned(r.guard && r.preceding_checks.empty())-2*unsigned(r.counter!=0));
        for (std::size_t i=0;i<rows.size();++i) {
            if (i==r.check) {
                if (!r.preceding_checks.empty()) {
                    out.push_back({rows[i].rva,r.preceding_checks});
                    if (sources) sources->compact.push_back(sources->preceding);
                }
                continue;
            }
            if (i==r.init || i==r.update) continue;
            if (i==r.open) out.push_back({rows[i].rva,std::move(header)});
            else if (i==r.close) out.push_back({rows[i].rva,"}"});
            else out.push_back(rows[i]);
            if (sources) {
                auto &s=*sources;
                if (i==r.open) {
                    auto &header=s.compact.emplace_back();
                    for (auto j:{r.init,r.open,r.update,r.close}) if (j<s.full.size()) s.append(header,s.full[j]);
                    if (r.guard) s.take(header,r.guard);
                } else if (i==r.close) s.compact.emplace_back();
                else s.compact.push_back(s.full[i]);
            }
        }
    }

    static std::string wrap(unsigned bits,const std::string &s,bool sign=false) {
        return (sign ? "i" : "u")+std::to_string(bits)+"("+s+")";
    }
    static const char *symbol(Mn m) {
        switch (m) {
        case ZYDIS_MNEMONIC_ADD:return " + ";
        case ZYDIS_MNEMONIC_SUB:return " - ";
        case ZYDIS_MNEMONIC_OR:return " | ";
        case ZYDIS_MNEMONIC_XOR:return " ^ ";
        case ZYDIS_MNEMONIC_AND:return " & ";
        case ZYDIS_MNEMONIC_IMUL:return " * ";
        case ZYDIS_MNEMONIC_SHL:return " << ";
        default:return " >> ";
        }
    }
    void line(U32 ip,std::string s,Id value=0,Id named=0) {
        if (sources) sources->line(value,named);
        rows.push_back({ip,std::string(indent,' ')+std::move(s)});
    }
    bool tight() const {return (g.graph.multi_exit || g.accessor || g.direct_calls) && !g.types;}
    static std::string constant_text(Mask k) {return k<1000 ? std::to_string(k) : "0x"+hex_rva(k);}
    void bind(Id id,std::string value) {
        const auto &n=g.nodes[id];
        unsigned_width[id]=0;
        text[id]="v"+std::to_string(++next);
        line(n.ip,text[id]+(tight() ? "=" : " = ")+value,id,id);
    }
    std::string call(const Node &n,bool positional) const {
        const auto &call=g.calls[n.value];
        const auto name=g.image.display_name(call.target);
        std::string f;
        if (positional) f=(name.empty() ? "sub_"+hex_rva(call.target) : name)+"(";
        else {
            f="call(+0x"+hex_rva(call.target);
            if (!name.empty()) f+=" "+name;
        }
        for (unsigned i=0;i<g.arg_count() && call.regs[i];++i) {
            const auto v=call.regs[i];
            if (positional) {
                if (i) f+=",";
                f+=text[v];
                continue;
            }
            const auto w=g.nodes[v].width;
            const auto cls=w==64 ? ZYDIS_REGCLASS_GPR64 : w==32 ? ZYDIS_REGCLASS_GPR32 :
                           w==16 ? ZYDIS_REGCLASS_GPR16 : ZYDIS_REGCLASS_GPR8;
            auto id=g.arg_regs()[i];
            if (w==8 && id>=4) id+=4; // AH..BH precede SPL..DIL.
            f+=", "+std::string(ZydisRegisterGetString(ZydisRegisterEncode(cls,id)))+"="+text[v];
        }
        return f+")";
    }
    // The consuming modular operation discards the same high bits.
    // Do not strip a truncation under a right shift or a comparison.
    const std::string &low(Id i,unsigned bits) const {
        const auto &v=g.nodes[i];
        if (v.width==bits && ((v.kind==Kind::Truncate && g.nodes[v.a].kind==Kind::Input) ||
            (v.kind==Kind::Extend && !g.types && (g.nodes[v.a].kind==Kind::Load ||
             g.nodes[v.a].kind==Kind::Compare)))) return text[v.a];
        return text[i];
    }
    // This is a property of the printed operand, not only of the
    // machine register. A binding or an assigned phi loses the explicit
    // cast. In particular, an input shortened before a right shift must
    // still be converted to unsigned at that width.
    std::string as_unsigned(Id i,unsigned bits) const {
        return unsigned_width[i]==bits ? text[i] : wrap(bits,low(i,bits));
    }

    // A chain of << 8 and disjoint additions is a bitwise concatenation.
    // Keep the physical byte reads, their order, and their individual
    // RVAs. Never replace them with a wider load or cross an observation.
    std::string packed_bytes(Id root) const {
        const auto &v=g.nodes;
        const auto bits=v[root].width;
        if (g.types || g.image.project || (bits!=32 && bits!=64) || v[root].uses!=1 ||
            v[root].conditional) return {};
        std::array<Id,8> lanes{};
        const auto byte=[&](Id i) -> Id {
            const auto &x=v[i],&load=v[x.a];
            if (x.kind!=Kind::Extend || x.uses!=1 || unsigned_width[i]!=bits ||
                load.kind!=Kind::Load || load.width!=8 || load.uses!=2 || load.conditional) return 0;
            return x.a;
        };
        Id value=root;
        unsigned count=0;
        while (count<bits/8) {
            if (const auto high=byte(value)) {
                lanes[count++]=high;
                break;
            }
            const auto &sum=v[value];
            if (sum.kind!=Kind::Binary || sum.width!=bits || sum.uses!=1 ||
                (value!=root && unsigned_width[value]!=bits) ||
                (sum.op!=ZYDIS_MNEMONIC_ADD && sum.op!=ZYDIS_MNEMONIC_OR && sum.op!=ZYDIS_MNEMONIC_XOR))
                return {};
            auto shift=sum.a,low=sum.b;
            if (!byte(low)) std::swap(shift,low);
            const auto &part=v[shift];
            if (!(lanes[count]=byte(low)) || part.kind!=Kind::Binary || part.op!=ZYDIS_MNEMONIC_SHL ||
                part.uses!=1 || unsigned_width[shift]!=bits || !g.constant(part.b,8)) return {};
            ++count;
            value=part.a;
        }
        if (count<2 || byte(value)!=lanes[count-1]) return {};
        const auto source=[&](Id load) {
            auto base=v[load].a;
            const auto &a=v[base];
            Mask offset=0;
            if (a.kind==Kind::Binary && v[a.b].kind==Kind::Constant &&
                (a.op==ZYDIS_MNEMONIC_ADD || a.op==ZYDIS_MNEMONIC_SUB)) {
                base=a.a;
                offset=a.op==ZYDIS_MNEMONIC_ADD ? v[a.b].value : 0-v[a.b].value;
            }
            return std::pair{base,offset};
        };
        const auto first=lanes[count-1];
        const auto [base,offset]=source(first);
        unsigned seen=0;
        for (auto i=first;i<root;++i) {
            switch (v[i].kind) {
            case Kind::Load:
                if (seen==count || lanes[count-1-seen]!=i || source(i)!=std::pair{base,offset+seen})
                    return {};
                ++seen;
                break;
            case Kind::Binary: case Kind::Constant: case Kind::Truncate: case Kind::Extend: case Kind::Sign:
                break;
            default:return {};
            }
        }
        if (seen!=count) return {};
        std::string result;
        for (unsigned i=count;i--;) {
            if (!result.empty()) result+=tight() ? "|" : " | ";
            // A byte shifted by at most 16 fits in the signed type of
            // integer promotion. Widen *before* every larger shift.
            result+=i>=3 ? wrap(bits,text[lanes[i]]) : text[lanes[i]];
            if (i) result+=(tight() ? "<<" : " << ")+std::to_string(i*8);
        }
        return wrap(bits,result);
    }

    // An array byte offset derived from a zero-extended dword fits in
    // 64 bits. Keep the widening before multiplication, even when the
    // subscript itself is folded into the address.
    std::string scaled_index(Id i) const {
        const auto &v=g.nodes[i];
        if (v.kind!=Kind::Binary || v.width!=64 || v.uses!=1 ||
            g.nodes[v.a].kind!=Kind::Extend || g.nodes[g.nodes[v.a].a].width>32 ||
            g.nodes[v.b].kind!=Kind::Constant) return {};
        auto k=g.nodes[v.b].value;
        if (v.op==ZYDIS_MNEMONIC_SHL && k<=31) k=bit(static_cast<unsigned>(k));
        else if (v.op!=ZYDIS_MNEMONIC_IMUL || k>UINT32_MAX) return {};
        return text[v.a]+" * "+std::to_string(k);
    }
    std::string summand(Id i,unsigned bits) const {
        const auto &v=g.nodes[i];
        if (v.kind==Kind::Binary && v.width==bits && v.uses==1 && unsigned_width[i]==bits) {
            if (bits==64) if (auto index=scaled_index(i);!index.empty()) return index;
            // Addition/subtraction at the same width consumes only the
            // low product. Multiplication already binds more tightly.
            if (v.op==ZYDIS_MNEMONIC_IMUL && g.nodes[v.b].kind==Kind::Constant)
                return low(v.a,bits)+" * "+low(v.b,bits);
        }
        return low(i,bits);
    }
    std::string address(Id i) const {
        const auto &v=g.nodes[i];
        if (v.kind==Kind::Binary && unsigned_width[i]==64) {
            if (tight() && g.nodes[v.b].kind==Kind::Constant &&
                (v.op==ZYDIS_MNEMONIC_ADD || v.op==ZYDIS_MNEMONIC_SUB))
                return text[v.a]+(v.op==ZYDIS_MNEMONIC_ADD ? "+" : "-")+text[v.b];
            return text[i].substr(4,text[i].size()-5);
        }
        return text[i];
    }
    // In a byte/word store only the low bits of a constant mask
    // matter. Stop at a binding, a non-bitwise operation or a load
    // of any other width. Even a zero mask must keep its source read.
    std::string masked_store(Id i,unsigned bits,unsigned depth=0) const {
        const auto &v=g.nodes[i];
        if (v.width==bits) return text[i];
        if (depth>=4 || v.width<bits || v.uses!=1 || !unsigned_width[i]) return {};
        if (v.kind==Kind::Extend || v.kind==Kind::Sign) return masked_store(v.a,bits,depth+1);
        if (v.kind!=Kind::Binary || g.nodes[v.b].kind!=Kind::Constant ||
            (v.op!=ZYDIS_MNEMONIC_AND && v.op!=ZYDIS_MNEMONIC_OR && v.op!=ZYDIS_MNEMONIC_XOR)) return {};
        auto src=masked_store(v.a,bits,depth+1);
        if (src.empty()) return {};
        src+=symbol(v.op)+constant_text(g.nodes[v.b].value&mask(bits));
        return depth ? "("+src+")" : src;
    }
    std::optional<std::string> comparison(const Node &n,bool inverse=false) const {
        if (n.kind==Kind::Either) {
            const bool flip=n.inverted!=inverse;
            auto a=comparison(g.nodes[n.a],flip),b=comparison(g.nodes[n.b],flip);
            if (!a || !b) return {};
            return a->substr(0,a->size()-1)+(flip ? " && " : " || ")+b->substr(1);
        }
        const auto &right=g.nodes[n.b];
        if (g.paired && &n==&g.nodes[g.paired] && g.types &&
            (n.op==ZYDIS_MNEMONIC_JZ || n.op==ZYDIS_MNEMONIC_JNZ)) {
            // Equal storage bits can have different field declarations.
            const bool equal=(n.op==ZYDIS_MNEMONIC_JZ)!=(inverse!=n.inverted);
            return "("+wrap(right.width,text[n.a])+(equal ? " == " : " != ")+wrap(right.width,text[n.b])+")";
        }
        if ((g.graph.multi_exit || g.direct_calls) && (n.op==ZYDIS_MNEMONIC_JZ || n.op==ZYDIS_MNEMONIC_JNZ) &&
            ((n.value==ZYDIS_MNEMONIC_CMP && right.kind==Kind::Constant) ||
             (n.value==ZYDIS_MNEMONIC_TEST && n.a==n.b))) {
            const bool equal=(n.op==ZYDIS_MNEMONIC_JZ)!=(inverse!=n.inverted);
            return "("+text[n.a]+(equal ? "==" : "!=")+(n.value==ZYDIS_MNEMONIC_TEST ? "0" : text[n.b])+")";
        }
        const bool sign=n.op==ZYDIS_MNEMONIC_JL || n.op==ZYDIS_MNEMONIC_JNL ||
            n.op==ZYDIS_MNEMONIC_JLE || n.op==ZYDIS_MNEMONIC_JNLE ||
            n.op==ZYDIS_MNEMONIC_JS || n.op==ZYDIS_MNEMONIC_JNS;
        const auto term=[&](Id i) -> const std::string & {
            const auto &v=g.nodes[i];
            // Signed comparisons already apply iN to both operands.
            if (sign && v.kind==Kind::Truncate && !g.types && unsigned_width[i]) return text[v.a];
            return text[i];
        };
        auto pred=comparison_condition(static_cast<Mn>(n.value),n.op,g.nodes[n.a].width,term(n.a),term(n.b),
            right.kind==Kind::Constant ? std::optional<Mask>(right.value) : std::nullopt,inverse!=n.inverted);
        if (!pred) return {};
        return "("+*pred+")";
    }
    struct IfRows {
        std::size_t first=0,other=0;
    };
    std::vector<IfRows> layout;
    std::vector<Id> forwarded;
    std::vector<bool> local;
    // Keep detailed rows and track the exact assignments for explain.
    // A final phi can become direct returns only if every path has no
    // further work after its assignment, including any forwarded load.
    struct Terminal {
        Id phi=0;
        std::size_t end=0;
        std::vector<std::pair<std::size_t,unsigned>> assignments;
    } terminal;
    bool terminal_copy(Id id) const {
        if (!terminal.phi) return false;
        while (forwarded[id]!=id && forwarded[id]) id=forwarded[id];
        return id==terminal.phi;
    }
    void assign(Id id,U32 ip,const std::string &value,Id source=0) {
        if (terminal_copy(id)) {
            terminal.assignments.emplace_back(rows.size(),indent);
            terminal.end=rows.size()+1;
        }
        line(ip,text[id]+" = "+value,source ? source : id,id);
    }
    // A nested diamond or load can bind directly to its only user.
    // Shared locals may also use the phi name within the same arm.
    // Keep the original instruction, never overwrite a pre-branch value.
    void plan_copies() {
        if (g.branches.empty()) return;
        forwarded.resize(g.nodes.size());
        for (const auto &region:g.branches) if (region.effects)
            for (const auto id:region.phis) forwarded[id]=id;
        plan_locals();
        const auto ret=g.nodes.back().a;
        if ((g.graph.multi_exit || g.direct_calls) && !g.graph.cyclic && !g.types && !g.image.project &&
            forwarded[ret] && g.nodes[ret].uses==1) terminal.phi=ret;
        for (const auto &region:g.branches) if (region.effects) {
            for (const auto id:region.phis) {
                const auto &p=g.nodes[id];
                if (!p.uses) continue;
                for (const auto input:{p.b,p.c}) {
                    const auto &v=g.nodes[input];
                    if (input<=region.begin || v.width!=p.width) continue;
                    if ((forwarded[input] && v.uses==1) || ((v.kind==Kind::Load || v.kind==Kind::Call) && v.uses==2) ||
                        (!local.empty() && local[input] && !forwarded[input]))
                        forwarded[input]=id;
                }
            }
        }
    }
    // Inline expressions carry their operands to the final use. Track
    // that point backwards before binding a repeated computation in a
    // conditional arm. A collapsed phi may have exported it past Join.
    void plan_locals() {
        if (g.graph.cyclic || g.has_call || g.types || g.branches.empty()) return;
        const auto candidate=[](const Node &v) {
            return v.conditional && v.uses>1 && (v.kind==Kind::Binary || extremum(v) ||
                v.kind==Kind::Divide || v.kind==Kind::Remainder);
        };
        if (std::none_of(g.nodes.begin(),g.nodes.end(),candidate)) return;
        local.resize(g.nodes.size());
        std::vector<Id> last(g.nodes.size()),ends;
        for (Id i=static_cast<Id>(g.nodes.size());--i;) {
            const auto &v=g.nodes[i];
            if (v.kind==Kind::Join || v.kind==Kind::Else || v.kind==Kind::Branch) {
                const auto &region=g.branches[v.value];
                if (!region.effects) continue;
                if (v.kind==Kind::Branch) ends.pop_back();
                else {
                    if (v.kind==Kind::Join) ends.push_back(i);
                    else ends.back()=i;
                    for (auto id:region.phis) if (g.nodes[id].uses) {
                        const Id arg=v.kind==Kind::Join ? g.nodes[id].c : g.nodes[id].b;
                        last[arg]=std::max(last[arg],i);
                    }
                }
            }
            if (!v.uses || (v.kind==Kind::Select && forwarded[i])) continue;
            local[i]=candidate(v) && !ends.empty() && last[i]<=ends.back();
            const auto use=local[i] || v.kind==Kind::Load ? i : std::max(i,last[i]);
            for (const auto arg:{v.a,v.b,v.c}) if (arg) last[arg]=std::max(last[arg],use);
        }
    }
    std::string arm(const Node &phi,Id input) const {
        const auto &v=g.nodes[input];
        return v.width==phi.width || v.kind==Kind::Constant ? text[input] : wrap(phi.width,text[input]);
    }
    // A pointer read in the preheader often feeds just a null check
    // and the initial loop cursor. Its old name can then become the
    // cursor. A separate use of the original pointer needs its own name.
    bool reuse_seed(Id p) const {
        const auto seed=g.nodes[p].a;
        const auto &v=g.nodes[seed];
        if (g.loops.size()!=1 || g.types || v.kind!=Kind::Load || v.conditional) return false;
        if (v.uses==2) return true; // observation and phi
        for (Id i=seed+1;i<p;++i) if (g.nodes[i].kind==Kind::Early) {
            const auto &c=g.nodes[g.nodes[i].a];
            if (c.uses==1 && v.uses==2u+(c.a==seed)+(c.b==seed)) return true;
        }
        return false;
    }
    std::size_t inner_first=0,inner_end=0;
    // The renderer knows the actual extent of each arm. Shorten only
    // single statements and a nested if that owns the entire else arm.
    bool single_statement(std::size_t header) {
        if ((!g.graph.multi_exit && !g.direct_calls) || rows.size()!=header+2) return false;
        const auto &stmt=rows.back().text;
        if (stmt.size()<=indent || !std::string_view(stmt).substr(indent).starts_with("mem") ||
            stmt.size()+rows[header].text.size()>124) return false;
        auto &line=rows[header].text;
        line.pop_back();
        line.append(stmt,indent);
        if (sources) sources->combine(header,rows.size()-1);
        rows.pop_back();
        return true;
    }
    void branch(const Node &n,Id current) {
        const auto &region=g.branches[n.value];
        if (!region.effects) return;
        auto &part=layout[n.value];
        const bool both=(region.then_effects && region.else_effects) ||
            std::any_of(region.phis.begin(),region.phis.end(),[&](Id id){return g.nodes[id].uses!=0;});
        if (n.kind==Kind::Branch) {
            const auto cond=both || region.then_effects ? text[n.a] :
                comparison(g.nodes[n.a],true).value_or("(!"+text[n.a]+")");
            part.first=rows.size();
            line(n.ip,"if "+cond+" {",current);
            ++indent;
            for (const auto id:region.phis) if (g.nodes[id].uses)
                text[id]=forwarded[id]!=id ? text[forwarded[id]] : "v"+std::to_string(++next);
            return;
        }
        if (n.kind==Kind::Else && !both) return;
        bool returns=false;
        for (const auto id:region.phis) {
            const auto &phi=g.nodes[id];
            if (!phi.uses) continue;
            const bool direct=terminal_copy(id);
            returns|=direct;
            const auto input=n.kind==Kind::Else ? phi.b : phi.c;
            if (forwarded[input]!=id) assign(id,g.nodes[input].ip,arm(phi,input),input);
            else if (direct && terminal.end!=rows.size()) terminal.phi=0;
        }
        if (n.kind==Kind::Else) {
            const auto short_then=single_statement(part.first);
            --indent;
            part.other=rows.size();
            line(n.ip,short_then ? "else {" : "} else {");
            ++indent;
            return;
        }
        if (g.graph.multi_exit && both && inner_first==part.other+1 && inner_end==rows.size()) {
            auto &line=rows[part.other].text;
            line.pop_back();
            line.append(rows[inner_first].text,indent);
            if (sources) sources->combine(part.other,inner_first);
            rows.erase(rows.begin()+inner_first);
            for (auto &[i,level]:terminal.assignments) if (i>inner_first) {
                --i;
                --level;
            }
            for (auto i=inner_first;i<rows.size();++i) rows[i].text.erase(0,1);
            --indent;
        } else {
            const auto compact=single_statement(both ? part.other : part.first);
            --indent;
            if (!compact) line(n.ip,"}");
        }
        inner_first=part.first;
        inner_end=rows.size();
        if (returns) terminal.end=rows.size();
    }
    // Fold a load only into the next observable operation. A comparison
    // feeding a guard is eager, unlike a ternary arm. Do not sink reads
    // across loop boundaries, independent stores or another read.
    bool inline_read(Id i) const {
        const bool twice=g.nodes[i].uses==3;
        if (!twice && g.nodes[i].uses!=2) return false;
        const bool guard_only=twice || !g.graph.multi_exit;
        Id cmp=0;
        for (auto j=i+1;j<g.nodes.size();++j) {
            const auto &v=g.nodes[j];
            if (v.kind==Kind::Begin || v.kind==Kind::End || v.kind==Kind::Join ||
                v.kind==Kind::Else || v.kind==Kind::Select) return false;
            if (!v.uses || v.kind==Kind::Constant || v.kind==Kind::Address || v.kind==Kind::Input) continue;
            if (v.kind==Kind::Binary && v.a!=i && v.b!=i && v.uses==1) continue;
            if (cmp) return v.a==cmp && (v.kind==Kind::Guard ||
                (g.graph.multi_exit && (v.kind==Kind::Early || v.kind==Kind::Branch)));
            if (v.kind==Kind::Store) return !guard_only && v.b==i;
            if (v.kind==Kind::Load) return !guard_only && v.a==i;
            if (v.kind!=Kind::Compare || v.uses!=1 || (v.a!=i && v.b!=i)) return false;
            // TEST x,x uses one value twice but prints it once. A CMP
            // or any additional reader must keep the materialized value.
            if (twice && (v.a!=v.b || v.value!=ZYDIS_MNEMONIC_TEST)) return false;
            cmp=j;
        }
        return false;
    }
    // Follow a read through a short chain of single-use values. The
    // consumer must evaluate it exactly once before any other effect
    // or control boundary. Loads have an extra use as an effect root.
    Id read_sink(Id source) const {
        const auto &nodes=g.nodes;
        auto current=source;
        auto uses=nodes[current].uses-1;
        if (!uses || uses>2) return 0;
        for (auto i=source+1;i<nodes.size() && i-source<=16;++i) {
            const auto &v=nodes[i];
            if (v.kind==Kind::Begin) return 0;
            if (v.kind==Kind::Else || v.kind==Kind::Join) {
                // The arm ends here. A phi copy emitted in this arm
                // is eager, a value used after the join is not.
                const auto &region=g.branches[v.value];
                if (!region.effects) continue;
                if (uses!=1) return 0;
                for (auto p:region.phis) {
                    const auto &phi=nodes[p];
                    if (phi.uses && (v.kind==Kind::Else ? phi.b : phi.c)==current &&
                        forwarded[current]!=p) return i;
                }
                return 0;
            }
            if (v.kind==Kind::Branch) {
                if (v.a!=current || nodes[current].kind!=Kind::Compare) return 0;
                // An effect-free branch has no header. The predicate
                // must still reach a single, eager select below.
                if (!v.uses) continue;
                // Each forwarded phi also references the predicate,
                // but the actual if header evaluates it only once.
                unsigned refs=1;
                for (auto p:g.branches[v.value].phis)
                    if (nodes[p].uses && nodes[p].a==current && forwarded[p]) ++refs;
                return uses==refs ? i : 0;
            }
            if (v.kind==Kind::End) {
                const auto &loop=g.loops[v.value];
                return uses==1 && std::any_of(loop.phis.begin(),loop.phis.end(),[&](Id p){
                    return nodes[p].uses && nodes[p].b==current;
                }) ? i : 0;
            }
            if (!v.uses) continue;
            const bool use=v.a==current || v.b==current;
            // TEST x,x has two edges but prints x once. Keep a CMP
            // or a second, independent use in a materialized variable.
            if (use && uses!=1 && !(uses==2 && v.kind==Kind::Compare &&
                v.value==ZYDIS_MNEMONIC_TEST && v.a==v.b)) return 0;
            switch (v.kind) {
            case Kind::Constant: case Kind::Address: case Kind::Input:continue;
            case Kind::Binary: case Kind::Truncate: case Kind::Extend: case Kind::Sign:
            case Kind::Compare: case Kind::Divide: case Kind::Remainder:
                if (!use) continue;
                if (v.uses>1 && (v.kind==Kind::Binary || v.kind==Kind::Divide || v.kind==Kind::Remainder) &&
                    (!v.conditional || (!local.empty() && local[i]))) return i;
                break;
            case Kind::Select:
                // CMOV reads its memory operand unconditionally. Only
                // the predicate is eager in the rendered ternary.
                if (v.a!=current || (!forwarded.empty() && forwarded[i])) return 0;
                if (v.uses>1 && !v.conditional) return i;
                break;
            case Kind::Load: case Kind::Accumulator: case Kind::Return: case Kind::Guard: case Kind::Early:
                return v.a==current ? i : 0;
            case Kind::Store:return use ? i : 0;
            case Kind::Call: {
                const auto &args=g.calls[v.value].regs;
                return uses==1 && std::find(args.begin(),args.end(),current)!=args.end() ? i : 0;
            }
            default:return 0;
            }
            current=i;
            uses=v.uses;
        }
        return 0;
    }

    // An ordinary target follows the load. A loop phi precedes it
    // and means "write this variable here" instead of deferring it.
    std::vector<Id> read_plan;
    void plan_read(Id load,Id target) {
        if (!target) return;
        if (read_plan.empty()) read_plan.resize(g.nodes.size());
        read_plan[load]=target;
    }
    void plan_cursor(Id end) {
        // A guarded advance can write the cursor at the load itself
        // if neither the test nor its early return needs the old one.
        // Reject parallel updates, post-tests and any intervening work.
        const auto &v=g.nodes;
        if (v[end].a) return;
        Id phi=0;
        for (auto p:g.loops[v[end].value].phis) if (v[p].uses && v[p].b!=p) {
            if (phi) return;
            phi=p;
        }
        if (!phi) return;
        const auto load=v[phi].b;
        if (load<=phi || load>=end || v[load].kind!=Kind::Load || v[load].conditional) return;
        Id test=0,guard=0;
        for (auto i=load+1;i<end;++i) {
            const auto &n=v[i];
            if (n.kind==Kind::Constant) continue;
            if (n.kind==Kind::Compare && !test && n.uses==1) test=i;
            else if (n.kind==Kind::Early && !guard && test && n.a==test) guard=i;
            else return;
        }
        if (!guard) return;
        const auto stable=[&](Id i){return i==load || i<phi || v[i].kind==Kind::Constant;};
        const auto &c=v[test];
        const auto ret=v[guard].b;
        if ((c.a!=load && c.b!=load) || !stable(c.a) || !stable(c.b) || !stable(ret)) return;
        if (v[load].uses==2u+(c.a==load)+(c.b==load)+(ret==load)) plan_read(load,phi);
    }
    void compact_reads(std::vector<NativeLine> &out) {
        if (g.paired && rows.size()==3 && out.empty()) {
            const auto *project=g.image.project.get();
            if (project && project->has_comments() && std::any_of(g.code.ops.begin(),g.code.ops.end(),
                    [&](const auto &op){return !project->comment(op.first).empty();})) return;
            const auto &pred=g.nodes[g.paired];
            const auto &a=g.nodes[pred.a],&b=g.nodes[pred.b];
            if (pred.uses==1 && a.uses==2 && b.uses==2 && a.ip==rows[0].rva && b.ip==rows[1].rva) {
                const auto sink=static_cast<Id>(g.nodes.size()-1);
                plan_read(pred.a,sink);
                plan_read(pred.b,sink);
            }
        }
        if (g.direct_calls && read_plan.empty()) read_plan.resize(g.nodes.size());
        if (read_plan.empty() || (!g.direct_calls && rows.size()<2) || (!out.empty() && !terminal.phi)) return;
        // Break long pointer walks into groups of three reads. Keep
        // the intermediate pointer at its own load and RVA.
        Id next_load=0;
        unsigned depth=0;
        for (Id i=1;i<read_plan.size();++i) {
            auto &sink=read_plan[i];
            if (!sink || g.nodes[sink].kind!=Kind::Load) continue;
            if (i!=next_load) depth=0;
            if (++depth==3) sink=0;
            next_load=sink;
        }
        Renderer shorter{g};
        if (sources) shorter.sources=std::make_unique<ScalarRows>(g);
        if (!shorter.render(read_plan) || shorter.rows.size()>rows.size() ||
            (!g.direct_calls && shorter.rows.size()==rows.size())) return;
        if (std::any_of(shorter.rows.begin(),shorter.rows.end(),[](const auto &r){return r.text.size()>136;}))
            return;
        if (out.empty()) {
            out=std::move(shorter.rows);
            if (sources) sources->compact=std::move(shorter.sources->full);
        } else if (shorter.terminal.phi) {
            // Re-prove direct returns against the new arm boundaries.
            std::vector<NativeLine> reduced;
            shorter.compact(reduced);
            if (!reduced.empty() && (reduced.size()<out.size() ||
                (g.direct_calls && reduced.size()==out.size()))) {
                out=std::move(reduced);
                if (sources) sources->compact=std::move(shorter.sources->compact);
            }
        }
    }

    bool render(const std::vector<Id> &placement={}) {
        text.resize(g.nodes.size());
        unsigned_width.resize(g.nodes.size());
        layout.resize(g.branches.size());
        plan_copies();
        if (!g.loops.empty()) {
            increments.resize(g.nodes.size());
            deferred_read.resize(g.nodes.size());
            for (Id i=1;i<g.nodes.size();++i) if (g.nodes[i].kind==Kind::End) {
                plan_updates(i);
                if (!g.dispatch) plan_repeat(i);
            }
        }
        // Inline only an immediately returned, single-use observation.
        // Never move a load across a call, a store or a control boundary.
        const auto ret=g.nodes.back().a;
        const auto &value=g.nodes[ret];
        const bool direct=(value.kind==Kind::Load || value.kind==Kind::Call) &&
            value.uses==2 && !value.conditional &&
            std::none_of(g.nodes.begin()+ret+1,g.nodes.end()-1,[](const auto &n){
                return n.uses || n.kind==Kind::Begin || n.kind==Kind::End;
            });
        Id previous_guard=0;
        const bool plan_reads=placement.empty() && !g.types && !g.image.project &&
            std::none_of(g.loops.begin(),g.loops.end(),[](const auto &l){return !l.order.empty();});
        Id last_read=0;
        // A return or a single cursor update may have no instruction
        // other than the folded read. Stores, calls and guards keep
        // their own instruction addresses.
        const auto read_ip=[&](Id i) {
            return last_read && placement[last_read]==i ? g.nodes[last_read].ip : g.nodes[i].ip;
        };
        std::size_t guard_row=0;
        std::string guard_test;
        for (Id i=1;i<g.nodes.size();++i) {
            const auto &n=g.nodes[i];
            if (n.kind==Kind::Branch || n.kind==Kind::Else || n.kind==Kind::Join) {
                branch(n,i);
                continue;
            }
            if (!n.uses && n.kind!=Kind::Begin && n.kind!=Kind::End) continue;
            const auto &x=text[n.a],&y=text[n.b];
            auto &t=text[i];
            switch (n.kind) {
            case Kind::Input:
                if (g.register_only) {
                    // These are ABI lanes, not recovered source parameters.
                    // Keep the entry version distinct from final rdx= writes.
                    if (!n.value || n.value>std::size(sysv_entry)) return false;
                    t=sysv_entry[n.value-1];
                } else t="arg"+std::to_string(n.value);
                break;
            case Kind::Constant:t=constant_text(n.value);break;
            case Kind::Insert: {
                const auto keep=mask(n.width)&~(mask(g.nodes[n.b].width)<<n.value);
                auto replacement=y;
                if (n.value) replacement="("+wrap(n.width,y)+" << "+std::to_string(n.value)+")";
                t=wrap(n.width,"("+x+" & "+constant_text(keep)+") | "+replacement);
                break;
            }
            case Kind::Lookup: {
                t="switch ("+x+") {";
                const auto &choices=g.dispatch->selections.at(n.ip).choices;
                for (unsigned j=0;j<choices.size();++j) {
                    if (j) t+=", ";
                    t+=j+1==choices.size() ? "default" : std::to_string(j);
                    t+=":";
                    const auto op=choices[j].operation;
                    const auto value=constant_text(choices[j].value);
                    if (op==ZYDIS_MNEMONIC_MOV) t+=value;
                    else if (op==ZYDIS_MNEMONIC_NOP) t+=y;
                    else if (op==ZYDIS_MNEMONIC_NOT) t+=wrap(n.width,"~"+y);
                    else if (op==ZYDIS_MNEMONIC_ROL || op==ZYDIS_MNEMONIC_ROR)
                        t+=(op==ZYDIS_MNEMONIC_ROL ? "rotl" : "rotr")+std::to_string(n.width)+"("+y+", "+value+")";
                    else t+=wrap(n.width,y+symbol(op)+value);
                }
                t+="}";
                break;
            }
            case Kind::Address:
                t=g.image.data_operand(static_cast<U32>(n.value));
                if (n.uses>1) bind(i,t);
                else if (!t.starts_with('&')) t="("+t+")";
                continue;
            case Kind::Truncate:
                t=wrap(n.width,x);
                unsigned_width[i]=static_cast<unsigned char>(n.width);
                break;
            case Kind::Extend: case Kind::Sign: {
                if (g.byte_predicate && i==ret && n.width==8 && g.nodes[n.a].kind==Kind::Compare) {
                    t=x;
                    break;
                }
                // A zero extension leaves its sign bit clear. Two sign
                // extensions also compose. Keep a sign extension under
                // a zero extension, every truncation and any binding.
                auto src=n.a;
                bool sign=n.kind==Kind::Sign;
                if (!placement.empty()) while (g.nodes[src].uses==1 && unsigned_width[src]) {
                    const auto &inner=g.nodes[src];
                    if (inner.kind==Kind::Extend) sign=false;
                    else if (!sign || inner.kind!=Kind::Sign) break;
                    src=inner.a;
                }
                const auto bits=g.nodes[src].width;
                if (!sign && g.types && g.nodes[src].kind==Kind::Load)
                    t=wrap(n.width,wrap(bits,text[src]));
                else t=sign ? wrap(n.width,wrap(bits,low(src,bits),true)) : wrap(n.width,text[src]);
                unsigned_width[i]=static_cast<unsigned char>(n.width);
                break;
            }
            case Kind::Binary: {
                if (!increments.empty() && increments[n.a] && g.nodes[n.a].b==i) continue;
                unsigned_width[i]=static_cast<unsigned char>(n.width);
                if (n.op==ZYDIS_MNEMONIC_ADD || n.op==ZYDIS_MNEMONIC_OR || n.op==ZYDIS_MNEMONIC_XOR) {
                    t=packed_bytes(i);
                    if (!t.empty()) break;
                }
                if (n.op==ZYDIS_MNEMONIC_ADD || n.op==ZYDIS_MNEMONIC_SUB) {
                    t=wrap(n.width,summand(n.a,n.width)+symbol(n.op)+summand(n.b,n.width));
                    break;
                }
                auto left=low(n.a,n.width);
                if (n.op==ZYDIS_MNEMONIC_SAR) left=wrap(n.width,left,true);
                if (n.op==ZYDIS_MNEMONIC_SHR || n.op==ZYDIS_MNEMONIC_SHL) {
                    if (n.width<32) left=wrap(32,x);
                    else left=as_unsigned(n.a,n.width);
                }
                t=wrap(n.width,left+symbol(n.op)+low(n.b,n.width));
                break;
            }
            case Kind::Divide: case Kind::Remainder:
                if (n.op==ZYDIS_MNEMONIC_DIV) {
                    t="("+as_unsigned(n.a,n.width)+(n.kind==Kind::Remainder ? " % " : " / ")+
                        std::to_string(n.value)+")";
                    break;
                }
                t=wrap(n.width,wrap(n.width,low(n.a,n.width),true)+(n.kind==Kind::Remainder ? " % " :
                    n.op==ZYDIS_MNEMONIC_SUB ? " / -" : " / ")+std::to_string(n.value));
                break;
            case Kind::Compare: case Kind::Either: {
                auto pred=comparison(n);
                if (!pred) return false;
                t=std::move(*pred);
                break;
            }
            case Kind::Select:
                if (!t.empty()) continue;
                if (g.constant(n.b,1) && g.constant(n.c,0)) t=x;
                else if (g.constant(n.b,0) && g.constant(n.c,1)) {
                    auto inverse=comparison(g.nodes[n.a],true);
                    if (!inverse) return false;
                    t=std::move(*inverse);
                }
                else t="("+x+" ? "+arm(n,n.b)+" : "+arm(n,n.c)+")";
                break;
            case Kind::Minimum: case Kind::Maximum:
                if (!increments.empty() && increments[n.a] && g.nodes[n.a].b==i) continue;
                t=minmax(n);
                break;
            case Kind::Load: {
                auto read="mem"+std::to_string(n.width)+"["+address(n.a)+"]";
                const auto target=placement.empty() ? 0 : placement[i];
                // The next node can name this very load EAX or RAX.
                // It needs no second temporary even in detailed output.
                const auto &next_node=g.nodes[i+1];
                const bool named=n.uses==2 && next_node.kind==Kind::Accumulator &&
                    next_node.a==i && next_node.ip==n.ip;
                if (!forwarded.empty() && forwarded[i]) {
                    t=text[forwarded[i]];
                    assign(i,n.ip,read);
                } else if (target && target<i) {
                    t=text[target];
                    line(n.ip,t+" = "+read,i,i);
                } else if (target) {
                    // A pair of reads belongs to the first instruction in execution order.
                    if (!last_read || placement[last_read]!=target) last_read=i;
                    t=std::move(read);
                } else if (named || (direct && i==ret) || (!deferred_read.empty() && deferred_read[i]) ||
                    ((g.graph.multi_exit || g.loop_return) && inline_read(i))) t=std::move(read);
                else {
                    if (plan_reads) plan_read(i,read_sink(i));
                    bind(i,std::move(read));
                }
                continue;
            }
            case Kind::Store: {
                const auto &src=g.nodes[n.b];
                auto rhs=src.kind==Kind::Address && y.starts_with('(') ? y.substr(1,y.size()-2) : y;
                if (g.accessor && n.width<=16 && src.kind==Kind::Truncate && src.uses==1 &&
                    unsigned_width[n.b] && g.nodes[src.a].kind==Kind::Binary) {
                    auto low=masked_store(src.a,n.width);
                    if (!low.empty()) rhs=std::move(low);
                }
                line(n.ip,"mem"+std::to_string(n.width)+"["+address(n.a)+
                    (tight() ? "]=" : "] = ")+rhs,i);
                continue;
            }
            case Kind::Early: {
                // Combine consecutive exits only when the same SSA value
                // is returned. Logical OR retains left-to-right evaluation.
                const auto term=g.nodes[n.a].kind==Kind::Either ? x : x.substr(1,x.size()-2);
                if (previous_guard && guard_row+1==rows.size() &&
                    (previous_guard==n.b || (g.nodes[previous_guard].kind==Kind::Constant &&
                     g.constant(n.b,g.nodes[previous_guard].value))) &&
                    rows.back().text.size()+x.size()<120) {
                    // Only the last guard is accounted for by zero trips.
                    // Keep the preceding short-circuit tests and their RVA.
                    if (i==repeat.guard) {
                        repeat.check=guard_row;
                        repeat.preceding_checks=rows.back().text;
                        if (sources) sources->preceding=sources->full.back();
                    }
                    if (sources) sources->take(sources->full.back(),i);
                    guard_test+=" || "+term;
                    rows.back().text=std::string(indent,' ')+"if ("+guard_test+") return "+y;
                } else {
                    guard_row=rows.size();
                    if (i==repeat.guard) repeat.check=guard_row;
                    previous_guard=n.b;
                    guard_test=term;
                    line(n.ip,"if "+x+" return "+y,i);
                }
                continue;
            }
            case Kind::Call: {
                // Positional arguments require the entire input prefix
                // and result of a verified helper. Keep the physical
                // signature in the detailed view.
                const bool positional=g.direct_calls && !placement.empty();
                auto expr=call(n,positional);
                if (n.uses==1) {
                    line(n.ip,std::move(expr),i);
                    continue;
                }
                if (!positional) expr+=n.width==32 ? ".eax" : ".rax";
                if (!forwarded.empty() && forwarded[i]) {
                    t=text[forwarded[i]];
                    assign(i,n.ip,expr);
                } else if ((direct && i==ret) || (positional && placement[i])) {
                    t=std::move(expr);
                    if (positional && placement[i]) last_read=i;
                } else {
                    if (plan_reads && g.direct_calls && n.uses==2) {
                        // Like a load, a single observed result may move
                        // into a mandatory expression, never past an effect.
                        const auto use=read_sink(i);
                        if (use && g.nodes[use].kind==Kind::Return) plan_read(i,use);
                    }
                    bind(i,std::move(expr));
                }
                continue;
            }
            case Kind::LoopPhi:
                if (!n.b) return false;
                if (n.b==i || (!increments[i] && reuse_seed(i))) {
                    t=x;
                    continue;
                }
                if (i==repeat.counter) repeat.init=rows.size();
                if (increments[i]) {
                    t="v"+std::to_string(++next);
                    line(n.ip,"u"+std::to_string(n.width)+" "+t+"="+low(n.a,n.width),i,i);
                } else bind(i,x);
                continue;
            case Kind::Snapshot:
                bind(i,x);
                continue;
            case Kind::Accumulator:
                t=n.value==2 ? "rdx" : (n.width==64 ? "rax" : "eax");
                line(n.ip,t+"="+x,i,i);
                continue;
            case Kind::Begin:
                repeat.open=rows.size();
                line(n.ip,n.value ? "do {" : "while (true) {");
                ++indent;
                continue;
            case Kind::Guard: {
                const bool header=!rows.empty() && rows.back().text==std::string(indent-1,' ')+"while (true) {";
                // Reverse the comparison, including its signedness, rather
                // than emitting a second negation around the entire test.
                const auto test=comparison(g.nodes[n.a],header==(n.value!=0));
                if (!test) return false;
                if (header) {
                    rows.back().text=std::string(indent-1,' ')+"while "+*test+" {";
                    rows.back().rva=n.ip;
                    if (sources) sources->take(sources->full.back(),i);
                } else {
                    // A preceding observation must still run on the
                    // final failed test. Keep the explicit break.
                    if (repeat.indexed) repeat.count=0;
                    line(n.ip,"if "+*test+" break",i);
                }
                continue;
            }
            case Kind::End: {
                const auto &loop=g.loops[n.value];
                if (plan_reads) plan_cursor(i);
                // Parallel assignment preserves a swap and updates that
                // still depend on an induction variable's previous value.
                std::string left,right;
                unsigned updated=0;
                for (auto v:loop.phis) {
                    const auto &p=g.nodes[v];
                    if (increments[v] || !p.uses || p.b==v || (!placement.empty() && placement[p.b]==v)) continue;
                    if (updated++) {left+=", ";right+=", ";}
                    left+=text[v];right+=text[p.b];
                }
                if (updated==1) line(read_ip(i),left+" = "+right);
                else if (updated) line(n.ip,"("+left+") = ("+right+")");
                if (sources && updated) {
                    for (auto v:loop.phis) {
                        const auto &p=g.nodes[v];
                        if (!increments[v] && p.uses && p.b!=v && (placement.empty() || placement[p.b]!=v))
                            sources->take(sources->full.back(),p.b);
                    }
                }
                for (auto p:loop.order) {
                    const auto &op=g.nodes[g.nodes[p].b];
                    if (extremum(op)) {
                        line(op.ip,text[p]+"="+minmax(op),g.nodes[p].b);
                        continue;
                    }
                    const auto rhs=increments[p];
                    const bool unit=g.constant(rhs,1);
                    auto update=unit && op.op==ZYDIS_MNEMONIC_ADD ? std::string("++") :
                                unit && op.op==ZYDIS_MNEMONIC_SUB ? std::string("--") :
                                compound(op.op)+low(rhs,op.width);
                    if (p==repeat.counter) repeat.update=rows.size();
                    line(op.ip,text[p]+update,g.nodes[p].b);
                }
                --indent;
                repeat.close=rows.size();
                line(n.ip,n.a ? "} while "+x : "}",n.a ? i : 0);
                continue;
            }
            case Kind::Return:
                result=x;
                if (g.physical_return()) {
                    if (g.byte_predicate) line(value.ip,"al="+x,ret);
                    line(n.ip,"ret");
                } else line(direct ? value.ip : read_ip(i),"return "+x,i);
                continue;
            default:return false;
            }
            // The long-expression fallback can introduce another
            // binding in the middle of a planned chain. Keep the
            // original view if that would invalidate the plan.
            if (t.size()>320 || (t.size()>96 && last_read && i<placement[last_read])) return false;
            if (!local.empty() && local[i]) {
                if (!forwarded[i]) bind(i,t);
                else {
                    auto value=std::exchange(t,text[forwarded[i]]);
                    unsigned_width[i]=0;
                    assign(i,n.ip,value);
                }
            } else if (!n.conditional && n.kind!=Kind::Input && n.kind!=Kind::Constant &&
                n.kind!=Kind::Compare && n.kind!=Kind::Either &&
                (t.size()>96 || (n.uses>1 && (n.kind==Kind::Select || n.kind==Kind::Lookup ||
                 n.kind==Kind::Binary || extremum(n) ||
                 n.kind==Kind::Divide || n.kind==Kind::Remainder))))
                bind(i,t);
        }
        if (result.empty() || indent || rows.size()>=g.code.ops.size()) return false;
        return std::all_of(rows.begin(),rows.end(),[](const auto &row){return row.text.size()<=360;});
    }
};
} // namespace

// Validate an explicitly spilled argument prefix against every use in
// a closed child. The caller may keep aliases above the outgoing frame,
// so a read or write to a stack argument must reject this projection.
std::optional<RegisterLeaf> ScalarCalls::frame(const Image &image,U32 target,const FunctionCode &code,
                                                bool &home_only,unsigned &work) {
    const auto local=ScalarFrame::find(code,image,target);
    if (!local) return {};
    const auto &abi=abi_at(image,target);
    RegisterLeaf effect;
    unsigned count=0;
    std::array<Mask,16> inputs{};
    for (auto it=local->body;it!=local->restore && count<abi.gprs.size();++it) {
        const auto &op=it->second;
        const auto &src=op.ops[1];
        if (op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || src.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            reg_id(src.reg.value)!=abi.gprs[count]) break;
        const auto at=local->offset(op.ops[0]);
        if (!at || (abi.shared_ordinals() ? *at!=8+count*8 :
            *at<local->bottom || *at+op.ops[0].size/8>local->top)) break;
        effect.widths[count]=src.size;
        inputs[abi.gprs[count++]]=mask(src.size);
    }
    if (!count) return {};
    ScalarPlan plan;
    if (!plan.project(image,code,*local) || plan.cyclic || plan.multi_exit) return {};
    const auto &cfg=function_cfg(image,code);
    ScalarCoverage ready(cfg,work);
    home_only=true;
    for (auto it=local->body;it!=local->restore;++it) {
        const auto &[ip,op]=*it;
        const auto &ins=op.ins;
        const auto pos=cfg.index_at(ip);
        const auto instruction=micro_op(image,code,ip,op);
        if (!instruction || micro::opaque(ins)) return {};
        const auto flags=instruction.flags();
        if (!ready.reads_flags(pos,flags.read)) return {};
        if (ins.meta.category==ZYDIS_CATEGORY_COND_BR || ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) {
            home_only=false;
            const auto regs=instruction.gprs();
            if (regs.read || regs.written || !op.direct || !op.destination || *op.direct<=ip ||
                (ins.mnemonic!=ZYDIS_MNEMONIC_JMP && !flags.read)) return {};
            continue;
        }
        switch (ins.mnemonic) {
        case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVZX: case ZYDIS_MNEMONIC_MOVSX:
        case ZYDIS_MNEMONIC_MOVSXD: case ZYDIS_MNEMONIC_CMP: case ZYDIS_MNEMONIC_TEST:
        case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_AND:
        case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR: case ZYDIS_MNEMONIC_SHL:
        case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_SAR: case ZYDIS_MNEMONIC_LEA: break;
        case ZYDIS_MNEMONIC_IMUL: if (ins.operand_count_visible<2) return {}; break;
        case ZYDIS_MNEMONIC_NOP: continue;
        default:return {};
        }
        const bool lea=ins.mnemonic==ZYDIS_MNEMONIC_LEA;
        for (unsigned i=0;i<ins.operand_count_visible;++i) {
            const auto &v=op.ops[i];
            if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const auto id=reg_id(v.reg.value);
                if (id==none || !(abi.volatile_gpr&bit(id))) return {};
            } else if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && !lea) {
                const auto at=local->offset(v);
                if (!at || *at<local->bottom) return {};
                if (*at>=8) {
                    if (!abi.shared_ordinals() || *at+v.size/8>8+8*count ||
                        (*at%8)*8+v.size>effect.widths[static_cast<unsigned>(*at/8)-1]) return {};
                } else {
                    home_only=false;
                    if (*at+v.size/8>local->top) return {};
                }
                if (!ready.stack(pos,{*at,v.size},v.actions)) return {};
            }
        }
        const auto regs=instruction.gprs();
        if (regs.written&~abi.volatile_gpr) return {};
        for (auto read=regs.read;read;read&=read-1) {
            const auto id=std::countr_zero(read);
            if (!lea && (id==4 || id==5)) continue; // normalized stack operand
            if (!(abi.volatile_gpr&bit(id))) return {};
            const auto use=lea ? mask(op.ops[0].size) : instruction.gpr(id).read;
            if (!ready.written(pos,id,use&~inputs[id])) return {};
        }
        ready.define(pos,instruction);
    }
    // A path without a result cannot contribute the caller's old RAX.
    if (!ready.written(cfg.index_at(local->restore->first),0,UINT64_MAX)) return {};
    effect.inputs=(1u<<count)-1;
    effect.written=abi.volatile_gpr;
    effect.result=64;
    return effect;
}

bool ScalarOperands::Choice::bind(unsigned a,unsigned b) {
    const auto fall=[&](unsigned id){return branch<id && id<fall_end;};
    if (!fall(a)) std::swap(a,b);
    if (!fall(a) || (guarded() ? b>=branch : b<taken || b>=taken_end)) return false;
    if (yes!=absent) return yes==a && no==b;
    yes=a;
    no=b;
    return true;
}

bool ScalarOperands::lower(const Image &image,const FunctionCode &code,const ScalarFrame &frame) {
    ScalarPlan plan;
    if (!plan.project(image,code,frame) || plan.multi_exit || plan.cyclic || !code.switches.empty() ||
        !code.jumps.empty() || !code.transfers.empty() || code.resume_rva) return false;
    const auto &cfg=function_cfg(image,code);
    const auto first=cfg.index_at(frame.body->first);
    const auto pos=[&](It it){return cfg.index_at(it->first)-first;};
    const auto end=pos(frame.restore);
    const auto &abi=abi_at(image,code.ops.begin()->first);
    if (abi.id==AbiId::Unknown) return false;
    // Only select the shapes this expression format can print. The
    // normal and post-dominator trees have already proved the join.
    const auto &head=plan.blocks.front();
    if (head.split()) {
        if (head.next!=1 || head.taken!=2 || (head.join!=2 && head.join!=3) ||
            head.join>plan.exit || plan.exit>head.join+1 || pos(head.last)<2) return false;
        const auto &left=plan.blocks[1],&right=plan.blocks[2];
        const auto arm_end=[&](const ScalarRegion &b) {
            return pos(b.last)-(std::prev(b.last)->second.ins.mnemonic==ZYDIS_MNEMONIC_JMP);
        };
        if (left.split() || !left.reaches(head.join) ||
            (head.join==3 && (right.split() || !right.reaches(head.join)))) return false;
        const auto target=pos(right.first);
        choice=Choice{pos(head.last)-1,arm_end(left),target,head.join==2 ? target : arm_end(right),
                      pos(plan.blocks[head.join].first)};
        if (choice->branch+1>=choice->fall_end || (choice->guarded() ? choice->join==end :
            target>=choice->taken_end)) return false;
    } else if (plan.exit!=1) return false;

    ScalarMemory memory;
    steps.reserve(end+1);
    for (unsigned r=0;r<plan.exit;++r) {
        const auto &block=plan.blocks[r];
        for (auto it=block.first;it!=block.last;++it) {
            const auto &[ip,op]=*it;
            const auto i=static_cast<unsigned>(steps.size());
            if (op.incoming && (!choice || (i!=choice->taken && i!=choice->join))) return false;
            auto &step=steps.emplace_back(it);
            const auto m=op.ins.mnemonic;
            if (m==ZYDIS_MNEMONIC_NOP) continue;
            const auto instruction=micro_op(image,code,ip,op);
            if (!instruction || micro::opaque(op.ins) || op.ins.meta.category==ZYDIS_CATEGORY_CALL) return false;
            const auto regs=instruction.gprs();
            step.writes=regs.written;
            step.reads=regs.read;
            // An isolated CDQ may be the sign correction of a high
            // product. Its proof consumes that live product as well.
            if (m==ZYDIS_MNEMONIC_CDQ && std::next(it)->second.ins.mnemonic!=ZYDIS_MNEMONIC_IDIV)
                step.reads|=abi.volatile_gpr;
            step.reads&=~((1u<<4)|(1u<<5)); // neither frame base is a scalar input
            if (m==ZYDIS_MNEMONIC_LEA) continue;
            for (unsigned j=0;j<op.ins.operand_count_visible;++j) {
                const auto &v=op.ops[j];
                if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY) continue;
                if (j>1) return false;
                const auto at=frame.offset(v);
                if (!at) {
                    if (pointee || v.actions!=ZYDIS_OPERAND_ACTION_READ) return false;
                    pointee=true;
                    continue;
                }
                if (*at>=abi.entry_stack()) {
                    const auto offset=*at-abi.entry_stack();
                    if (arm(i) || v.actions!=ZYDIS_OPERAND_ACTION_READ || offset%8 || offset>=64*8) return false;
                    step.argument=static_cast<unsigned>(abi.gprs.size()+1+offset/8);
                    continue; // one binding per incoming argument read
                }
                step.store=v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE;
                if (*at>0) {
                    if (!abi.shared_ordinals() || *at%8 || *at>abi.shadow || (step.store && arm(i))) return false;
                    homes=true;
                } else if (*at<frame.bottom || *at+v.size/8>frame.top) return false;
                if (!memory.add(ip,{*at,v.size},v.actions,r)) return false;
                stores|=step.store;
            }
        }
    }
    if (steps.size()!=end) return false;
    steps.emplace_back(frame.restore).reads=1; // RAX at the balanced exit
    ScalarMemory::Links links;
    if (!memory.link(cfg,*plan.dominance,false,&links) || !memory.all_consumed()) return false;
    // The expression printer needs an occurrence for each assignment.
    // Reuse the same schedule and live bindings as the statement view,
    // with instruction positions in place of coarse region IDs.
    ScalarSchedule program;
    const auto range=[&](unsigned id) {
        const auto &b=plan.blocks[id];
        return std::pair{pos(b.first),pos(b.last)};
    };
    using Op=ScalarSchedule::Op;
    if (!plan.schedule(program,false,false,range)) return false;
    const auto index=[&](const ScalarSchedule::Event &e) {return e.op==Op::Result ? end : e.part;};
    if (!program.bind(reg_count,end,[&](const ScalarSchedule::Event &e,const auto &read,const auto &write) {
            if (e.op!=Op::Body && e.op!=Op::Result) return;
            const auto &step=steps[index(e)];
            for (auto set=step.reads;set;set&=set-1) read(std::countr_zero(set));
            for (auto set=step.writes;set;set&=set-1) write(std::countr_zero(set));
        })) return false;
    for (const auto &e:program.events) for (auto id:e.inputs) {
        const auto &value=program.values[id];
        const auto &writer=program.events[value.owner];
        auto &input=steps[index(e)].inputs[value.lane];
        if (writer.op==Op::Entry) input=entry;
        else if (writer.op==Op::Body) input=writer.part;
        else {
            if (writer.op!=Op::Join || e.op!=Op::Result || !choice || choice->join!=end) return false;
            const auto &a=program.events[program.values[value.first].owner];
            const auto &b=program.events[program.values[value.second].owner];
            if (a.op!=Op::Body || b.op!=Op::Body || !choice->bind(a.part,b.part)) return false;
            input=choice->branch;
        }
    }
    for (unsigned i=0;i<=end;++i) {
        auto &step=steps[i];
        const auto &[ip,op]=*step.row;
        const auto link=links.find(ip);
        if (link==links.end()) continue;
        const auto &args=link->second;
        const auto &v=op.ops[op.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY ? 0 : 1];
        for (auto writer:args.writers) {
            const auto &from=steps[writer-first].row->second.ops[0];
            if (from.mem.base!=v.mem.base || from.size!=v.size) return false;
        }
        step.initial=args.from_entry && args.writers.empty();
        const auto at=memory.at(ip).address;
        if (step.store && at>0) {
            // Home words are not initialized by the ABI. The sole
            // definition must spill the corresponding intact argument.
            const auto &src=op.ops[1];
            if (op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || src.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                reg_id(src.reg.value)!=abi.gprs[at/8-1] || !step.incoming(src.reg.value)) return false;
        }
        if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_READ)) continue;
        if (args.writers.size()==1) step.memory=args.writers.front()-first;
        else if (choice && choice->join<=i && args.writers.size()==2 &&
                 choice->bind(args.writers[0]-first,args.writers[1]-first)) step.memory=choice->branch;
        else return false;
        if (arm(step.memory)) return false; // the merged assignment must be the first consumer
    }
    if (choice) {
        if (choice->yes==absent) return false;
        for (unsigned i=choice->branch+1;i<choice->join;++i)
            if (steps[i].store && (choice->join==end || (i!=choice->yes && i!=choice->no))) return false;
    }
    return true;
}

std::optional<std::string> scalar_flow(const Image &image,const FunctionCode &original,U32 entry,
                                      unsigned result_width,std::vector<NativeLine> &rows,
                                      std::vector<NativeLine> &compact,std::vector<NativeSourceMap> *sources,ScalarCalls &callees) {
    if (original.ops.size()<5 || !original.jumps.empty() ||
        !original.transfers.empty() || original.resume_rva || !rows.empty() || !original.partial.empty()) return {};
    const auto *types=original.automatic_types ? original.automatic_types.get() : image.project.get();
    std::unique_ptr<ScalarSwitch> dispatch;
    if (!original.switches.empty()) {
        if (types || !original.local_dispatch_closed()) return {};
        dispatch=std::make_unique<ScalarSwitch>();
        if (!dispatch->reduce(image,original,entry)) return {};
    }
    const auto &code=dispatch ? dispatch->flow : original;
    if (types) {
        const auto &locals=types->local_variables();
        if (!locals.slots.empty() || !locals.registers.empty() || types->mixed_read_names()) return {};
        for (unsigned i=0;i<6;++i) {
            const auto name=types->parameter(entry,i).name;
            if (name.size()>1 && name[0]=='v' && name[1]>='0' && name[1]<='9') return {};
        }
    }
    auto frame=dispatch ? dispatch->frame
                        : ScalarFrame::find(code,image,entry,true);
    if (!frame) return {};
    const bool pair=independent_result(code);
    if (pair && !dispatch) return {};
    ScalarNodes s{image,code,*frame,types,entry,image.sysv_abi(),dispatch.get(),callees};
    s.report_pair=pair;
    FoldSources folds;
    if (sources) s.folds=&folds;
    if (!s.prepare(result_width) || !scalar_bindings(s,result_width)) return {};
    s.live_values();
    if (dispatch) {
        std::set<U32> live;
        for (const auto &n:s.nodes) if (n.kind==Kind::Lookup && n.uses) {
            if (!dispatch->find(n.ip)) return {};
            live.insert(n.ip);
        }
        if (live.size()!=dispatch->selections.size()) return {};
    }
    Renderer render{s};
    if (sources) render.sources=std::make_unique<ScalarRows>(s);
    if (!render.render()) return {};
    if (s.register_only && render.rows.size()>default_native_limit) return {};
    if (!dispatch) render.compact(compact);
    if (s.counted_only && compact.empty() && !s.loop_return) return {};
    if (!dispatch) render.compact_reads(compact);
    if (s.accessor && s.storage.empty() && compact.empty() &&
        (!s.byte_predicate || render.rows.size()+1>=code.ops.size())) return {};
    if (sources) {
        sources->resize(2);
        if (render.rows.size()==render.sources->full.size()) ScalarRows::publish(render.sources->full,(*sources)[0]);
        if (compact.size()==render.sources->compact.size()) ScalarRows::publish(render.sources->compact,(*sources)[1]);
    }
    rows=std::move(render.rows);
    // Like field_stores, publish physical assignments without claiming
    // a C result type or the contents of the entire return register.
    if (s.physical_return()) return {};
    return std::move(render.result);
}
} // namespace dfa::native
