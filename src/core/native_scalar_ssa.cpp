#include "native_leaf_slots.hpp"
#include "native_project.hpp"
#include "native_quotient.hpp"
#include "native_xref_decode.hpp"
#include <bit>
#include <algorithm>
#include <array>
#include <limits>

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
constexpr unsigned reg_count=16, locations=64, max_blocks=63;
constexpr Mask mask(unsigned width) { return UINT64_MAX>>(64-width); }
unsigned reg_id(Reg r) {
    const auto full=ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r);
    if (full<ZYDIS_REGISTER_RAX || full>ZYDIS_REGISTER_R15 ||
        (r>=ZYDIS_REGISTER_AH && r<=ZYDIS_REGISTER_BH)) return none;
    return full-ZYDIS_REGISTER_RAX;
}
constexpr unsigned win_args[]={1,2,8,9},sysv_args[]={7,6,2,1,8,9};

struct Block {
    It first,last;
    unsigned next=none,taken=none;
    Mask incoming=0,dominators=0,post=0,writes=0;
    unsigned latch=none,exit=none;
    Mask loop=0;
    bool observes=false;
    Mask edges() const {
        return (next==none ? 0 : bit(next)) | (taken==none ? 0 : bit(taken));
    }
    bool split() const { return taken!=none && next!=none; }
};

// All exits must restore the same frame. Compare entire instructions,
// rejecting incoming edges in the middle of any epilogue copy.
struct Graph {
    std::vector<Block> blocks;
    unsigned exit=0;
    Mask all=0;

    bool multi_exit=false;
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

    bool build(const Image &image,const ScalarFrame &frame,It tail) {
        std::map<U32,std::optional<It>> starts{{frame.body->first,frame.body},{frame.restore->first,frame.restore}};
        std::vector<U32> returns;
        for (auto it=frame.body;it!=frame.restore;++it) {
            const auto &op=it->second;
            const auto kind=op.ins.meta.category;
            if (op.remote_label) return false;
            if (kind==ZYDIS_CATEGORY_RET) {
                const auto first=epilogue(image,frame,tail,it);
                if (!first) return false;
                returns.push_back((*first)->first);
                starts.emplace((*first)->first,*first);
                starts.emplace(std::next(it)->first,std::next(it));
                continue;
            }
            if (kind!=ZYDIS_CATEGORY_COND_BR && kind!=ZYDIS_CATEGORY_UNCOND_BR) continue;
            if (!op.direct || !op.destination || !op.ins.raw.imm[0].is_relative ||
                *op.direct<frame.body->first || *op.direct>frame.restore->first ||
                (kind==ZYDIS_CATEGORY_UNCOND_BR && op.ins.mnemonic!=ZYDIS_MNEMONIC_JMP)) return false;
            starts.emplace(*op.direct,std::nullopt);
            starts.emplace(std::next(it)->first,std::next(it));
        }
        if (starts.size()>max_blocks) return false;
        multi_exit=!returns.empty();
        for (auto it=frame.body;it!=frame.restore;++it)
            if (auto found=starts.find(it->first);found!=starts.end()) found->second=it;
        blocks.reserve(starts.size());
        for (auto &[ip,it]:starts) {
            if (!it) return false;
            if (!blocks.empty()) blocks.back().last=*it;
            blocks.push_back({*it,frame.restore});
        }
        exit=static_cast<unsigned>(blocks.size()-1);
        all=bit(exit+1)-1;
        for (unsigned i=0;i<exit;++i) {
            auto &b=blocks[i];
            if (std::binary_search(returns.begin(),returns.end(),b.first->first)) {
                b.last=b.first;
                b.next=exit;
                blocks[exit].incoming|=bit(i);
                continue;
            }
            const auto &op=std::prev(b.last)->second;
            const auto cat=op.ins.meta.category;
            if (cat!=ZYDIS_CATEGORY_UNCOND_BR) b.next=i+1;
            if (cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR)
                b.taken=static_cast<unsigned>(std::distance(starts.begin(),starts.find(*op.direct)));
            for (auto e=b.edges();e;e&=e-1) blocks[std::countr_zero(e)].incoming|=bit(i);
        }
        for (auto &b:blocks) b.dominators=b.post=all;
        blocks.front().dominators=1;
        blocks.back().post=bit(exit);
        bool changed=true;
        while (changed) {
            changed=false;
            for (unsigned i=1;i<=exit;++i) {
                auto in=blocks[i].incoming;
                if (!in) return false;
                Mask d=all;
                for (;in;in&=in-1) d&=blocks[std::countr_zero(in)].dominators;
                d|=bit(i);
                changed|=d!=blocks[i].dominators;
                blocks[i].dominators=d;
            }
            for (unsigned i=exit;i--;) {
                Mask p=all;
                for (auto e=blocks[i].edges();e;e&=e-1) p&=blocks[std::countr_zero(e)].post;
                p|=bit(i);
                changed|=p!=blocks[i].post;
                blocks[i].post=p;
            }
        }
        for (unsigned i=0;i<exit;++i) {
            const auto &b=blocks[i];
            for (auto e=b.edges()&b.dominators;e;e&=e-1) {
                const unsigned head=std::countr_zero(e);
                auto &h=blocks[head];
                if (h.latch!=none) return false;
                h.latch=i;
                h.loop=bit(head);
                Mask pending=bit(i)&~h.loop;
                while (pending) {
                    const auto j=std::countr_zero(pending);
                    if (!(blocks[j].dominators&bit(head))) return false;
                    h.loop|=bit(j);
                    pending=(pending|blocks[j].incoming)&~h.loop;
                }
                for (auto members=h.loop;members;members&=members-1) {
                    const unsigned j=std::countr_zero(members);
                    auto outside=blocks[j].edges()&~h.loop;
                    if (!outside) continue;
                    if (h.exit!=none || !blocks[j].split() || (j!=head && j!=i)) return false;
                    h.exit=std::countr_zero(outside);
                }
                if (h.exit==none) return false;
            }
        }
        return true;
    }

    unsigned join(unsigned block) const {
        const auto candidates=blocks[block].post&~bit(block);
        for (auto p=candidates;p;p&=p-1) {
            const unsigned i=std::countr_zero(p);
            if (blocks[i].post==candidates) return i;
        }
        return none;
    }
    // Pure straight-line returns can leave the enclosing region early.
    // Never speculate a load, call or store from a guarded block.
    bool pure_tail(unsigned block) const {
        Mask seen=0;
        while (block!=exit) {
            const auto &b=blocks[block];
            if (b.observes || b.split() || b.loop || (seen&bit(block))) return false;
            seen|=bit(block);
            block=b.next!=none ? b.next : b.taken;
        }
        return true;
    }
};

// Registers and proven stack slots share a namespace. Zero means "no
// reaching definition". Integer instructions create immutable values.
// External reads are ordered effects, never interned or speculated.
enum class Kind { Input,Constant,Truncate,Extend,Sign,Binary,Divide,Remainder,Compare,Select,
                  Address,Load,Store,Call,LoopPhi,Snapshot,Begin,Guard,End,Branch,Else,Join,Early,Return };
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
struct State {
    std::array<Id,locations> id{};
    Id left=0,right=0;
    Mn condition=ZYDIS_MNEMONIC_INVALID;
};
struct Cell {
    std::int64_t offset;
    unsigned bits;
    Reg base;
};
struct LoopValues {
    std::vector<Id> phis;
    std::vector<Id> order;
};
struct BranchValues {
    std::vector<Id> phis;
    bool effects=false,then_effects=false,else_effects=false;
};
struct Arguments {
    U32 target;
    std::array<Id,6> regs{};
};

struct Builder {
    const Image &image;
    const FunctionCode &code;
    const ScalarFrame &frame;
    const Project *types;
    const U32 entry;
    const bool sysv;
    Graph graph;
    std::vector<Cell> cells;
    std::vector<Node> nodes{{Kind::Input,0,0}};
    std::vector<LoopValues> loops;
    std::vector<BranchValues> branches;
    std::vector<Arguments> calls;
    Mask visited=0;
    U32 pc=0;
    unsigned conditional=0;
    bool homes=false,has_call=false;
    unsigned splits=0,merges=0,cmovs=0,effects=0,visits=0,return_width=0;
    std::array<Id,6> low_args{};
    const unsigned *arg_regs() const {return sysv ? sysv_args : win_args;}
    unsigned arg_count() const {return sysv ? 6u : 4u;}
    unsigned end() const {return reg_count+static_cast<unsigned>(cells.size());}
    Mask volatile_regs() const {
        return bit(0)|bit(1)|bit(2)|bit(8)|bit(9)|bit(10)|bit(11)|(sysv ? bit(6)|bit(7) : 0);
    }
    unsigned location(const Operand &v,bool create=false) {
        if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) return reg_id(v.reg.value);
        if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY) return none;
        const auto at=frame.offset(v);
        if (!at) return none;
        const auto top=*at+v.size/8;
        if (*at>=8 && !sysv && !(*at&7) && *at<=32) {
            homes=true;
        } else if (*at<frame.bottom || top>frame.top) return none;
        for (unsigned i=0;i<cells.size();++i) {
            const auto &x=cells[i];
            if (*at>=x.offset+x.bits/8 || top<=x.offset) continue;
            if (x.offset==*at && x.bits==v.size && x.base==v.mem.base) return reg_count+i;
            return none;
        }
        if (!create || end()>=locations) return none;
        cells.push_back({*at,v.size,v.mem.base});
        return end()-1;
    }
    bool prepare() {
        if (!graph.build(image,frame,std::prev(code.ops.end()))) return false;
        for (auto &block:graph.blocks) {
            splits+=block.split();
            for (auto it=block.first;it!=block.last;++it) {
                const auto &op=it->second;
                cmovs+=op.ins.meta.category==ZYDIS_CATEGORY_CMOV;
                if (op.ins.meta.category==ZYDIS_CATEGORY_CALL) {
                    has_call=true;
                    block.observes=true;
                    block.writes|=volatile_regs();
                }
                if (auto ext=accumulator_extension(op.ins.mnemonic);ext.source!=ZYDIS_REGISTER_NONE) {
                    const auto dest=reg_id(ext.destination);
                    if (dest==none || ext.high) return false;
                    block.writes|=bit(dest);
                }
                for (unsigned i=0;i<op.ins.operand_count_visible;++i) {
                    const auto &v=op.ops[i];
                    if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && op.ins.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
                    const auto id=location(v,true);
                    if (id==none && v.type==ZYDIS_OPERAND_TYPE_MEMORY && op.ins.mnemonic!=ZYDIS_MNEMONIC_LEA)
                        block.observes=true;
                    if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && (v.mem.base==ZYDIS_REGISTER_RSP ||
                        v.mem.base==ZYDIS_REGISTER_RBP) && (id==none || op.ins.mnemonic==ZYDIS_MNEMONIC_LEA))
                        return false;
                    if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                    if (id==none && v.type==ZYDIS_OPERAND_TYPE_MEMORY && op.ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
                        v.mem.type==ZYDIS_MEMOP_TYPE_MEM && v.mem.segment==ZYDIS_REGISTER_DS) continue;
                    if (id==none || (id<reg_count && !(volatile_regs()&bit(id)) &&
                        id!=reg_id(frame.scratch))) return false;
                    block.writes|=bit(id);
                }
            }
        }
        if (has_call) {
            if ((!sysv && frame.sp>-32) || (frame.sp+8)%16) return false;
            for (const auto &cell:cells) if (cell.offset<frame.sp+(sysv ? 0 : 32)) return false;
        }
        // Keep the existing register-only predicate/set folding unless
        // the graph also has distinct returns or a chain of selects.
        if (cells.empty()) return (graph.multi_exit && splits>=2) || (cmovs>=2 && !splits && !code.back_edge) ||
            (code.back_edge && splits>=2 && std::none_of(graph.blocks.begin(),graph.blocks.end(),
             [](const Block &b){return b.observes;}));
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
    Id convert(Id id,unsigned bits,bool sign=false) {
        if (!id) return 0;
        const auto &v=nodes[id];
        if (v.width==bits) return id;
        if (v.kind==Kind::Constant) {
            auto value=v.value;
            if (sign && (value&bit(v.width-1))) value|=~mask(v.width);
            return literal(bits,value);
        }
        if (bits<v.width && (v.kind==Kind::Extend || v.kind==Kind::Sign) && nodes[v.a].width>=bits)
            return convert(v.a,bits);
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
    Id corrected_high(Id h,Id sign,bool add_sign,bool reverse) {
        const auto &correction=nodes[sign];
        if (correction.kind!=Kind::Binary || correction.op!=(add_sign ? ZYDIS_MNEMONIC_SHR : ZYDIS_MNEMONIC_SAR)
            || !constant(correction.b,31)) return 0;
        const Id input=correction.a;
        unsigned extra=0;
        if (nodes[h].kind==Kind::Binary && nodes[h].op==ZYDIS_MNEMONIC_SAR) {
            if (nodes[nodes[h].b].kind!=Kind::Constant) return 0;
            extra=static_cast<unsigned>(nodes[nodes[h].b].value);
            h=nodes[h].a;
        }
        const bool adjusted=nodes[h].kind==Kind::Binary && nodes[h].op==ZYDIS_MNEMONIC_ADD;
        if (adjusted) {
            if (nodes[h].a!=input && nodes[h].b!=input) return 0;
            h=nodes[h].a==input ? nodes[h].b : nodes[h].a;
        }
        if (nodes[h].kind!=Kind::Truncate || nodes[h].width!=32) return 0;
        const auto &shift=nodes[nodes[h].a];
        if (shift.width!=64 || shift.kind!=Kind::Binary || nodes[shift.b].kind!=Kind::Constant) return 0;
        const auto count=static_cast<unsigned>(nodes[shift.b].value);
        if (count<32 || (count!=32 && adjusted) ||
            (shift.op!=ZYDIS_MNEMONIC_SAR && !(shift.op==ZYDIS_MNEMONIC_SHR && count==32))) return 0;
        const auto &p=nodes[shift.a];
        if (p.kind!=Kind::Binary || p.op!=ZYDIS_MNEMONIC_IMUL || nodes[p.a].kind!=Kind::Sign ||
            nodes[p.a].a!=input || nodes[p.b].kind!=Kind::Constant) return 0;
        auto m=nodes[p.b].value;
        if (adjusted) {
            if (m<UINT64_MAX-INT32_MAX+1) return 0;
            m&=UINT32_MAX;
        } else if (m>INT32_MAX) return 0;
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
            const auto l=x.value,r=y.value;
            switch (op) {
            case ZYDIS_MNEMONIC_ADD:return literal(width,l+r);
            case ZYDIS_MNEMONIC_SUB:return literal(width,l-r);
            case ZYDIS_MNEMONIC_IMUL:return literal(width,l*r);
            case ZYDIS_MNEMONIC_AND:return literal(width,l&r);
            case ZYDIS_MNEMONIC_OR:return literal(width,l|r);
            case ZYDIS_MNEMONIC_XOR:return literal(width,l^r);
            default:break;
            }
        }
        if (constant(b,0) && (op==ZYDIS_MNEMONIC_ADD || op==ZYDIS_MNEMONIC_SUB || op==ZYDIS_MNEMONIC_OR ||
            op==ZYDIS_MNEMONIC_XOR || op==ZYDIS_MNEMONIC_SHL || op==ZYDIS_MNEMONIC_SHR || op==ZYDIS_MNEMONIC_SAR))
            return a;
        if ((op==ZYDIS_MNEMONIC_IMUL && constant(b,1)) || (op==ZYDIS_MNEMONIC_AND && constant(b,mask(width)))) return a;
        if (a==b) {
            if (op==ZYDIS_MNEMONIC_AND || op==ZYDIS_MNEMONIC_OR) return a;
            if (op==ZYDIS_MNEMONIC_XOR || op==ZYDIS_MNEMONIC_SUB) return literal(width,0);
            if (op==ZYDIS_MNEMONIC_ADD) return binary(ZYDIS_MNEMONIC_IMUL,width,a,literal(width,2));
        }
        if (width==32 && (op==ZYDIS_MNEMONIC_SUB || op==ZYDIS_MNEMONIC_ADD)) {
            const bool plus=op==ZYDIS_MNEMONIC_ADD;
            if (const auto q=corrected_high(a,b,plus,false)) return q;
            if (const auto q=corrected_high(b,a,plus,!plus)) return q;
            Id q=0;
            U32 factor=0;
            unsigned fuel=24;
            if (!plus && multiple(b,a,q,factor,fuel) && factor==nodes[q].value)
                return add({Kind::Remainder,32,pc,a,0,0,ZYDIS_MNEMONIC_INVALID,factor});
        }
        return add({Kind::Binary,width,pc,a,b,0,op});
    }

    Id address(const State &s,const Operand &v,unsigned width) {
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
    Id operand(const State &s,const Operand &v,unsigned width) {
        if (v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) return literal(width,v.imm.value.u);
        if (v.size!=8 && v.size!=16 && v.size!=32 && v.size!=64) return 0;
        const auto i=location(v);
        if (i!=none) return read(s.id[i],v.size);
        if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
            v.mem.segment!=ZYDIS_REGISTER_DS || v.mem.base==ZYDIS_REGISTER_RBP ||
            v.mem.base==ZYDIS_REGISTER_RSP) return 0;
        const auto at=address(s,v,64);
        return at ? add({Kind::Load,v.size,pc,at}) : 0;
    }

    Id predicate(const State &s,Mn cc) {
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
        if (nodes[yes].width!=nodes[no].width) {
            if (std::min(nodes[yes].width,nodes[no].width)<32) return 0;
            yes=convert(yes,64);
            no=convert(no,64);
        }
        if (nodes[yes].kind==Kind::Constant && constant(no,nodes[yes].value)) return yes;
        return add({Kind::Select,nodes[yes].width,pc,cond,yes,no});
    }

    // Verify that the direct callee uses only its private frame and the
    // Win64 home area. A stack argument could alias a caller local.
    // Validate all accesses, including branches not taken on one path.
    bool register_callee(U32 target,std::array<unsigned,6> &widths) const {
        const auto range=image.function_range(target);
        if (!range || range->first!=target || range->second-target>512 ||
            image.go_code(target) || (!sysv && image.vectorcall_entry(target))) return false;
        std::pmr::monotonic_buffer_resource memory;
        FunctionCode child(&memory);
        child.bound=range->second;
        for (auto ip=target;ip<*child.bound;) {
            auto &op=child.ops[ip];
            ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
            if (!intel_decoder().read_data(image.at(ip,true),op.ins,args) ||
                op.ins.length>*child.bound-ip || child.ops.size()>96) return false;
            std::copy_n(args,op.ins.operand_count_visible,op.ops);
            ip+=op.ins.length;
        }
        const auto local=ScalarFrame::find(child,image,target);
        if (!local) return false;
        auto body=local->body;
        unsigned count=0;
        while (body!=local->restore && count<arg_count()) {
            const auto &op=body->second;
            if (op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || op.ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                reg_id(op.ops[1].reg.value)!=arg_regs()[count]) break;
            const auto at=local->offset(op.ops[0]);
            if (!at || (sysv ? (*at<local->bottom || *at+op.ops[0].size/8>local->top) :
                *at!=8+count*8)) break;
            widths[count++]=op.ops[1].size;
            ++body;
        }
        if (!count) return false;
        // A store of ECX proves only a dword argument. Do not print that
        // call signature if the callee later reads the incoming RCX, or
        // an uninitialized scratch register. Intersect available widths
        // at every forward join before checking the next instruction.
        using Widths=std::array<unsigned,reg_count>;
        Widths ready{};
        for (unsigned i=0;i<count;++i) ready[arg_regs()[i]]=widths[i];
        std::map<U32,Widths> incoming;
        auto intersect=[](Widths &a,const Widths &b) {
            for (unsigned i=0;i<reg_count;++i) a[i]=std::min(a[i],b[i]);
        };
        for (auto it=body;it!=local->restore;++it) {
            const auto &[ip,op]=*it;
            if (const auto in=incoming.find(ip);in!=incoming.end()) intersect(ready,in->second);
            const auto &ins=op.ins;
            if (ins.meta.category==ZYDIS_CATEGORY_COND_BR || ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) {
                const auto dest=std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s;
                if (!ins.raw.imm[0].is_relative || dest<=ip || dest>local->restore->first ||
                    !child.ops.contains(static_cast<U32>(dest))) return false;
                if (ins.mnemonic!=ZYDIS_MNEMONIC_JMP &&
                    !comparison_condition(ZYDIS_MNEMONIC_TEST,ins.mnemonic,32,"a","a")) return false;
                auto [in,added]=incoming.try_emplace(static_cast<U32>(dest),ready);
                if (!added) intersect(in->second,ready);
                continue;
            }
            switch (ins.mnemonic) {
            case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVZX: case ZYDIS_MNEMONIC_MOVSX:
            case ZYDIS_MNEMONIC_MOVSXD: case ZYDIS_MNEMONIC_CMP: case ZYDIS_MNEMONIC_TEST:
            case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_AND:
            case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR: case ZYDIS_MNEMONIC_SHL:
            case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_SAR: case ZYDIS_MNEMONIC_LEA: break;
            case ZYDIS_MNEMONIC_IMUL: if (ins.operand_count_visible<2) return false; break;
            default:return false;
            }
            for (unsigned i=0;i<ins.operand_count_visible;++i) {
                const auto &v=op.ops[i];
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                    const auto id=reg_id(v.reg.value);
                    if (id==none || !(volatile_regs()&bit(id))) return false;
                    if ((v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) && ready[id]<v.size) return false;
                } else if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                    if (ins.mnemonic==ZYDIS_MNEMONIC_LEA) {
                        for (auto reg:{v.mem.base,v.mem.index}) if (reg!=ZYDIS_REGISTER_NONE) {
                            const auto id=reg_id(reg);
                            if (id==none || ready[id]<std::min<unsigned>(op.ops[0].size,ins.address_width))
                                return false;
                        }
                    } else {
                        const auto at=local->offset(v);
                        if (!at || *at<local->bottom || (*at+v.size/8>local->top &&
                            (sysv || *at<8 || *at+v.size/8>8+8*count))) return false;
                        if (*at>=8 && (*at%8)*8+v.size>widths[static_cast<unsigned>(*at/8)-1]) return false;
                    }
                }
            }
            if (op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                op.ops[0].actions==ZYDIS_OPERAND_ACTION_WRITE) {
                const auto id=reg_id(op.ops[0].reg.value);
                const auto bits=op.ops[0].size;
                ready[id]=bits>=32 ? 64 : std::max<unsigned>(ready[id],bits);
            }
        }
        return true;
    }
    bool call(State &s,const FunctionOp &op) {
        if (conditional || calls.size()>=8 || !op.direct || op.linked() ||
            op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || !op.ins.raw.imm[0].is_relative) return false;
        std::array<unsigned,6> widths{};
        if (!register_callee(*op.direct,widths)) return false;
        auto &args=calls.emplace_back(Arguments{*op.direct});
        for (unsigned i=0;i<arg_count() && widths[i];++i) {
            args.regs[i]=read(s.id[arg_regs()[i]],widths[i]);
            if (!args.regs[i]) return false;
        }
        for (Mask set=volatile_regs();set;set&=set-1) s.id[std::countr_zero(set)]=0;
        s.id[0]=add({Kind::Call,64,pc,0,0,0,ZYDIS_MNEMONIC_INVALID,calls.size()-1});
        s.left=s.right=0;
        return true;
    }

    bool step(State &s,const FunctionOp &op) {
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        const auto *v=op.ops;
        if (m==ZYDIS_MNEMONIC_NOP) return true;
        if (m==ZYDIS_MNEMONIC_CALL) return call(s,op);
        if (const auto ext=accumulator_extension(m);ext.source!=ZYDIS_REGISTER_NONE && !ext.high) {
            const auto a=read(s.id[0],ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64,ext.source));
            return (s.id[0]=convert(a,ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64,ext.destination),true))!=0;
        }
        if (!ins.operand_count_visible) return false;
        const unsigned w=v[0].size;
        if (w!=8 && w!=16 && w!=32 && w!=64) return false;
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
        if (dest>=reg_count && cells[dest-reg_count].offset>0) {
            const auto pos=static_cast<unsigned>(cells[dest-reg_count].offset/8)-1;
            if (s.id[dest] || m!=ZYDIS_MNEMONIC_MOV || v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                reg_id(v[1].reg.value)!=win_args[pos] || !s.id[win_args[pos]] ||
                nodes[s.id[win_args[pos]]].kind!=Kind::Input ||
                nodes[s.id[win_args[pos]]].value!=pos+1) return false;
        }
        auto src=[&](unsigned i){return operand(s,v[i],w);};
        Id result=0;
        switch (m) {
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
        case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_AND:
        case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR: case ZYDIS_MNEMONIC_IMUL:
        case ZYDIS_MNEMONIC_SHL: case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_SAR: {
            if (ins.operand_count_visible<2) return false;
            const unsigned i=ins.operand_count_visible-1;
            if ((m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) &&
                v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                v[0].reg.value==v[1].reg.value) result=literal(w,0);
            else {
                auto a=src(i-1),b=src(i);
                if (m==ZYDIS_MNEMONIC_SHL || m==ZYDIS_MNEMONIC_SHR || m==ZYDIS_MNEMONIC_SAR) {
                    if (v[i].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return false;
                    const auto n=v[i].imm.value.u&(w==64 ? 63 : 31);
                    if (n>=w) return false;
                    b=literal(w,n);
                }
                result=binary(m,w,a,b);
            }
            s.left=s.right=0;
            break;
        }
        default: {
            const auto cc=branch_for_select(m);
            if (cc==ZYDIS_MNEMONIC_INVALID || dest>=reg_count) return false;
            auto pred=predicate(s,cc);
            if (ins.meta.category==ZYDIS_CATEGORY_SETCC) result=convert(pred,8);
            else if (ins.meta.category==ZYDIS_CATEGORY_CMOV && w>=32) result=select(pred,src(1),src(0));
            else return false;
        }}
        if (m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC || m==ZYDIS_MNEMONIC_ADD ||
            m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_OR ||
            m==ZYDIS_MNEMONIC_XOR) {
            s.left=s.right=result;
            s.condition=ZYDIS_MNEMONIC_INVALID;
        }
        s.id[dest]=result;
        return result!=0;
    }

    bool enter(State &s,unsigned index,Id &cond) {
        if ((visited&bit(index)) || index==graph.exit || nodes.size()>2048 || ++visits>128) return false;
        visited|=bit(index);
        const auto &b=graph.blocks[index];
        for (auto it=b.first;it!=b.last;++it) {
            pc=it->first;
            const auto &op=it->second;
            if (op.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) break;
            if (op.ins.meta.category==ZYDIS_CATEGORY_COND_BR) {
                cond=predicate(s,op.ins.mnemonic);
                return cond!=0;
            }
            if (!step(s,op)) return false;
        }
        return true;
    }

    // Seed potentially loop-carried locations before visiting the body.
    // Only live phis require a valid definition on the back edge. A call
    // may clobber a scratch that is redefined before the next iteration.
    bool cycle(State &s,unsigned head,unsigned depth) {
        const auto &header=graph.blocks[head];
        if (conditional || loops.size()>=8 || depth>=16) return false;
        const unsigned index=static_cast<unsigned>(loops.size());
        loops.emplace_back();
        const auto first=nodes.size();
        Mask writes=0;
        for (auto p=header.loop;p;p&=p-1) writes|=graph.blocks[std::countr_zero(p)].writes;
        std::vector<std::pair<unsigned,Id>> input;
        for (unsigned i=0;i<end();++i) if ((writes&bit(i)) && s.id[i]) {
            const auto old=s.id[i];
            if (nodes[old].kind==Kind::Input && types && types->typed(entry) &&
                types->parameter(entry,static_cast<unsigned>(nodes[old].value)-1).bits<64) return false;
            s.id[i]=add({Kind::LoopPhi,nodes[old].width,nodes[old].ip,old});
            input.emplace_back(i,s.id[i]);
            loops[index].phis.push_back(s.id[i]);
        }
        const bool bottom=header.latch==head || !header.split();
        add({Kind::Begin,0,header.first->first,0,0,0,ZYDIS_MNEMONIC_INVALID,bottom});
        State body=s;
        body.left=body.right=0;
        Id cond=0;
        if (!enter(body,head,cond)) return false;
        const auto latch=header.latch;
        auto guard=[&](const Block &b) {
            if (!cond || (b.taken!=header.exit && b.next!=header.exit)) return false;
            if (!bottom) add({Kind::Guard,0,pc,cond,0,0,ZYDIS_MNEMONIC_INVALID,b.taken==header.exit});
            s=body;
            return true;
        };
        if (header.split()) {
            if (!guard(header)) return false;
            const auto start=header.taken==header.exit ? header.next : header.taken;
            if (latch!=head && !walk(body,start,head,depth+1)) return false;
        } else {
            const auto start=header.next!=none ? header.next : header.taken;
            if (!walk(body,start,latch,depth+1) || !enter(body,latch,cond) ||
                !guard(graph.blocks[latch])) return false;
        }
        pc=std::prev(graph.blocks[latch].last)->first;
        for (auto [i,id]:input) {
            const auto back=body.id[i];
            const auto bits=nodes[id].width;
            if (back && (nodes[back].width==bits || (bits==64 && nodes[back].width==32))) {
                const auto value=convert(back,bits);
                nodes[id].b=value;
            }
        }
        Id test=0;
        if (bottom) {
            // The latch tests the values *after* this iteration. Reuse
            // those same phi names for the test and all normal exits. A
            // separate copy of the old value must survive the assignment.
            std::vector<std::pair<Id,Id>> copies;
            const auto after=[&](Id old) {
                if (old<first || nodes[old].kind==Kind::Constant || nodes[old].kind==Kind::Address) return old;
                for (auto p:loops[index].phis) if (nodes[p].b==old) return p;
                if (nodes[old].kind==Kind::Load || nodes[old].kind==Kind::Call) return old;
                for (auto [id,copy]:copies) if (id==old) return copy;
                const auto copy=add({Kind::Snapshot,nodes[old].width,nodes[old].ip,old});
                copies.emplace_back(old,copy);
                return copy;
            };
            auto pred=nodes[cond];
            pred.a=after(pred.a);
            pred.b=after(pred.b);
            pred.inverted=graph.blocks[latch].taken==header.exit;
            for (auto &id:s.id) id=after(id);
            test=add(pred);
        }
        add({Kind::End,0,pc,test,0,0,ZYDIS_MNEMONIC_INVALID,index});
        s.left=s.right=0;
        return (visited&header.loop)==header.loop;
    }

    Id returned(const State &s) {
        // A full EAX definition already supplies the zero-extended result.
        return read(s.id[0],return_width ? return_width : (nodes[s.id[0]].width==32 ? 32u : 64u));
    }

    bool walk(State &s,unsigned p,unsigned stop,unsigned depth=0) {
        if (depth>16) return false;
        while (p!=stop) {
            if (p>=graph.exit || (visited&bit(p))) return false;
            const auto &b=graph.blocks[p];
            if (b.loop) {
                if (!cycle(s,p,depth)) return false;
                p=b.exit;
                continue;
            }
            Id cond=0;
            if (!enter(s,p,cond)) return false;
            if (!b.split()) {
                p=b.next!=none ? b.next : b.taken;
                continue;
            }
            const auto join=graph.join(p);
            if (!cond || join==none) return false;
            unsigned yes=b.taken,no=b.next;
            if ((graph.multi_exit || code.back_edge) && join==graph.exit && stop==graph.exit && !conditional) {
                const bool a=graph.pure_tail(yes),d=graph.pure_tail(no);
                if (a!=d) {
                    // A return has no back edge. Keep its state out of
                    // every subsequent phi, including the first loop.
                    State early=s;
                    const auto prefix=visited;
                    const auto branch=pc;
                    ++conditional;
                    if (!walk(early,a ? yes : no,join,depth+1)) return false;
                    const auto result=returned(early);
                    if (!result) return false;
                    --conditional;
                    nodes[cond].inverted=!a;
                    add({Kind::Early,0,branch,cond,result});
                    const auto done=visited;
                    visited=prefix;
                    if (!walk(s,a ? no : yes,stop,depth+1)) return false;
                    visited|=done;
                    return true;
                }
            }
            if (graph.multi_exit && graph.blocks[yes].split() && !graph.blocks[no].split()) {
                std::swap(yes,no);
                nodes[cond].inverted=true;
            }
            // Value-only arms can become ternaries. Reads and writes
            // remain guarded in their original arms, even if their results
            // die. Shared short-circuit tails may be visited on both
            // exclusive paths, within the global block and node budgets.
            State taken=s;
            const auto branch=pc;
            const auto index=branches.size();
            branches.emplace_back();
            const auto effect_count=effects;
            const auto prefix=visited;
            add({Kind::Branch,0,pc,cond,0,0,ZYDIS_MNEMONIC_INVALID,index});
            ++conditional;
            if (!walk(taken,yes,join,depth+1)) return false;
            const auto mid=effects;
            add({Kind::Else,0,branch,0,0,0,ZYDIS_MNEMONIC_INVALID,index});
            const auto taken_blocks=visited;
            visited=prefix;
            if (!walk(s,no,join,depth+1)) return false;
            visited|=taken_blocks;
            --conditional;
            pc=branch;
            auto &region=branches[index];
            region.effects=effects!=effect_count;
            region.then_effects=mid!=effect_count;
            region.else_effects=mid!=effects;
            add({Kind::Join,0,pc,0,0,0,ZYDIS_MNEMONIC_INVALID,index});
            for (unsigned i=0;i<end();++i) {
                if (s.id[i]==taken.id[i]) continue;
                if (region.effects && nodes[s.id[i]].width!=nodes[taken.id[i]].width) {
                    s.id[i]=0;
                    continue;
                }
                const auto previous=nodes.size();
                s.id[i]=select(cond,taken.id[i],s.id[i]);
                if (s.id[i]) {
                    ++merges;
                    if (s.id[i]>=previous && nodes[s.id[i]].kind==Kind::Select) region.phis.push_back(s.id[i]);
                }
            }
            s.left=s.right=0;
            p=join;
        }
        return true;
    }

    bool build(unsigned width) {
        return_width=width;
        State s;
        for (unsigned i=0;i<(sysv ? 6u : 4u);++i) {
            const auto bits=types && types->typed(entry) ? types->parameter(entry,i).bits : 64u;
            if (!bits) continue;
            s.id[sysv ? sysv_args[i] : win_args[i]]=add({Kind::Input,64,entry,0,0,0,ZYDIS_MNEMONIC_INVALID,i+1});
        }
        if (!walk(s,0,graph.exit) || (visited|bit(graph.exit))!=graph.all ||
            (!homes && loops.empty() && !merges && cmovs<2 && !effects)) return false;
        pc=code.ops.rbegin()->first;
        const auto result=returned(s);
        if (!result) return false;
        add({Kind::Return,0,pc,result});
        return nodes.size()<=2048;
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
            case Kind::Store: case Kind::Load: case Kind::Call: case Kind::Return: case Kind::Guard: case Kind::Early:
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
    }
};

// Rendering is separate from value construction. Each materialized value
// retains an instruction address for paging and the assembly view.
struct Renderer {
    Builder &g;
    std::vector<NativeLine> rows;
    std::vector<std::string> text;
    unsigned next=0,indent=0;
    std::string result;
    std::vector<Id> increments;
    std::vector<bool> deferred_read;

    // A tuple reads every old value before assigning any new one. Emit
    // ordinary updates only if every reader can run before its writer.
    // Cycles (including swaps) and compound dependencies keep the tuple.
    void plan_updates(Id end_node) {
        const auto &end=g.nodes[end_node];
        if (!end.a || g.types) return;
        auto &loop=g.loops[end.value];
        std::vector<Id> pending;
        Id load=0,consumer=0;
        for (auto p:loop.phis) {
            const auto &phi=g.nodes[p];
            if (!phi.uses || phi.b==p) continue;
            const auto &v=g.nodes[phi.b];
            if (v.kind!=Kind::Binary || v.uses!=1 || v.width<32 || v.a!=p ||
                (v.op!=ZYDIS_MNEMONIC_ADD && v.op!=ZYDIS_MNEMONIC_SUB)) return;
            const auto &rhs=g.nodes[v.b];
            if (rhs.kind==Kind::Load) {
                if (load || rhs.conditional) return;
                load=v.b;
                consumer=p;
            } else if (rhs.kind!=Kind::Input && rhs.kind!=Kind::Constant && rhs.kind!=Kind::LoopPhi &&
                       !(rhs.kind==Kind::Truncate && g.nodes[rhs.a].kind==Kind::Input)) return;
            pending.push_back(p);
        }
        if (pending.size()<2) return;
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
                    (v.kind==Kind::Snapshot && !v.uses);
            })) deferred_read[load]=true;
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
    void line(U32 ip,std::string s) {rows.push_back({ip,std::string(indent,' ')+std::move(s)});}
    void bind(Id id,std::string value) {
        const auto &n=g.nodes[id];
        text[id]="v"+std::to_string(++next);
        line(n.ip,text[id]+(g.graph.multi_exit && !g.types ? "=" : " = ")+value);
    }
    std::string call(const Node &n) const {
        const auto &call=g.calls[n.value];
        std::string f="call(+0x"+hex_rva(call.target);
        const auto name=g.image.display_name(call.target);
        if (!name.empty()) f+=" "+name;
        for (unsigned i=0;i<g.arg_count() && call.regs[i];++i) {
            const auto v=call.regs[i];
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
            (v.kind==Kind::Extend && !g.types && g.nodes[v.a].kind==Kind::Load))) return text[v.a];
        return text[i];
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
        if (v.kind==Kind::Binary && v.width==bits && v.uses==1 && text[i].starts_with('u')) {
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
        if (v.kind==Kind::Binary && v.width==64 && text[i].starts_with("u64(")) {
            if (g.graph.multi_exit && !g.types && g.nodes[v.b].kind==Kind::Constant &&
                (v.op==ZYDIS_MNEMONIC_ADD || v.op==ZYDIS_MNEMONIC_SUB))
                return text[v.a]+(v.op==ZYDIS_MNEMONIC_ADD ? "+" : "-")+text[v.b];
            return text[i].substr(4,text[i].size()-5);
        }
        return text[i];
    }
    std::optional<std::string> comparison(const Node &n,bool inverse=false) const {
        const auto &right=g.nodes[n.b];
        if (g.graph.multi_exit && (n.op==ZYDIS_MNEMONIC_JZ || n.op==ZYDIS_MNEMONIC_JNZ) &&
            ((n.value==ZYDIS_MNEMONIC_CMP && right.kind==Kind::Constant) ||
             (n.value==ZYDIS_MNEMONIC_TEST && n.a==n.b))) {
            const bool equal=(n.op==ZYDIS_MNEMONIC_JZ)!=(inverse!=n.inverted);
            return "("+text[n.a]+(equal ? "==" : "!=")+(n.value==ZYDIS_MNEMONIC_TEST ? "0" : text[n.b])+")";
        }
        auto pred=comparison_condition(static_cast<Mn>(n.value),n.op,g.nodes[n.a].width,text[n.a],text[n.b],
            right.kind==Kind::Constant ? std::optional<Mask>(right.value) : std::nullopt,inverse!=n.inverted);
        if (!pred) return {};
        return "("+*pred+")";
    }
    struct IfRows {
        std::size_t first=0,other=0;
    };
    std::vector<IfRows> layout;
    std::size_t inner_first=0,inner_end=0;
    // The renderer knows the actual extent of each arm. Shorten only
    // single statements and a nested if that owns the entire else arm.
    bool single_statement(std::size_t header) {
        if (!g.graph.multi_exit || rows.size()!=header+2) return false;
        const auto &stmt=rows.back().text;
        if (stmt.size()<=indent || !std::string_view(stmt).substr(indent).starts_with("mem") ||
            stmt.size()+rows[header].text.size()>124) return false;
        auto &line=rows[header].text;
        line.pop_back();
        line.append(stmt,indent);
        rows.pop_back();
        return true;
    }
    void branch(const Node &n) {
        const auto &region=g.branches[n.value];
        if (!region.effects) return;
        auto &part=layout[n.value];
        const bool both=(region.then_effects && region.else_effects) ||
            std::any_of(region.phis.begin(),region.phis.end(),[&](Id id){return g.nodes[id].uses!=0;});
        if (n.kind==Kind::Branch) {
            const auto cond=both || region.then_effects ? text[n.a] :
                comparison(g.nodes[n.a],true).value_or("(!"+text[n.a]+")");
            part.first=rows.size();
            line(n.ip,"if "+cond+" {");
            ++indent;
            for (const auto id:region.phis) if (g.nodes[id].uses)
                text[id]="v"+std::to_string(++next);
            return;
        }
        if (n.kind==Kind::Else && !both) return;
        for (const auto id:region.phis) {
            const auto &phi=g.nodes[id];
            if (!phi.uses) continue;
            const auto input=n.kind==Kind::Else ? phi.b : phi.c;
            line(g.nodes[input].ip,text[id]+" = "+text[input]);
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
            rows.erase(rows.begin()+inner_first);
            for (auto i=inner_first;i<rows.size();++i) rows[i].text.erase(0,1);
            --indent;
        } else {
            const auto compact=single_statement(both ? part.other : part.first);
            --indent;
            if (!compact) line(n.ip,"}");
        }
        inner_first=part.first;
        inner_end=rows.size();
    }
    // Fold a load only into the next observable operation. A comparison
    // feeding a guard is eager, unlike a ternary arm. Do not sink reads
    // across loop boundaries, independent stores or another read.
    bool inline_read(Id i) const {
        if (g.nodes[i].uses!=2) return false;
        Id cmp=0;
        for (auto j=i+1;j<g.nodes.size();++j) {
            const auto &v=g.nodes[j];
            if (v.kind==Kind::Begin || v.kind==Kind::End || v.kind==Kind::Join ||
                v.kind==Kind::Else || v.kind==Kind::Select) return false;
            if (!v.uses || v.kind==Kind::Constant || v.kind==Kind::Address || v.kind==Kind::Input) continue;
            if (v.kind==Kind::Binary && v.a!=i && v.b!=i && v.uses==1) continue;
            if (cmp) return (v.kind==Kind::Early || v.kind==Kind::Branch) && v.a==cmp;
            if (v.kind==Kind::Store) return v.b==i;
            if (v.kind==Kind::Load) return v.a==i;
            if (v.kind!=Kind::Compare || v.uses!=1 || (v.a!=i && v.b!=i)) return false;
            cmp=j;
        }
        return false;
    }
    bool render() {
        g.live_values();
        text.resize(g.nodes.size());
        layout.resize(g.branches.size());
        if (!g.loops.empty()) {
            increments.resize(g.nodes.size());
            deferred_read.resize(g.nodes.size());
            for (Id i=1;i<g.nodes.size();++i) if (g.nodes[i].kind==Kind::End) plan_updates(i);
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
        std::size_t guard_row=0;
        std::string guard_test;
        for (Id i=1;i<g.nodes.size();++i) {
            const auto &n=g.nodes[i];
            if (n.kind==Kind::Branch || n.kind==Kind::Else || n.kind==Kind::Join) {
                branch(n);
                continue;
            }
            if (!n.uses && n.kind!=Kind::Begin && n.kind!=Kind::End) continue;
            const auto &x=text[n.a],&y=text[n.b],&z=text[n.c];
            auto &t=text[i];
            switch (n.kind) {
            case Kind::Input:t="arg"+std::to_string(n.value);break;
            case Kind::Constant:t=n.value<1000 ? std::to_string(n.value) : "0x"+hex_rva(n.value);break;
            case Kind::Address:
                t=g.image.data_operand(static_cast<U32>(n.value));
                if (n.uses>1) bind(i,t);
                else if (!t.starts_with('&')) t="("+t+")";
                continue;
            case Kind::Truncate:case Kind::Extend:t=wrap(n.width,x);break;
            case Kind::Sign:t=wrap(n.width,wrap(g.nodes[n.a].width,x,true));break;
            case Kind::Binary: {
                if (!increments.empty() && increments[n.a] && g.nodes[n.a].b==i) continue;
                if (n.op==ZYDIS_MNEMONIC_ADD || n.op==ZYDIS_MNEMONIC_SUB) {
                    t=wrap(n.width,summand(n.a,n.width)+symbol(n.op)+summand(n.b,n.width));
                    break;
                }
                auto left=low(n.a,n.width);
                if (n.op==ZYDIS_MNEMONIC_SAR) left=wrap(n.width,left,true);
                if (n.op==ZYDIS_MNEMONIC_SHR || n.op==ZYDIS_MNEMONIC_SHL) {
                    if (n.width<32) left=wrap(32,x);
                    else if (g.nodes[n.a].kind==Kind::Extend) left=x;
                    else left=wrap(n.width,left);
                }
                t=wrap(n.width,left+symbol(n.op)+low(n.b,n.width));
                break;
            }
            case Kind::Divide: case Kind::Remainder:
                t="u32(i32("+low(n.a,32)+")"+(n.kind==Kind::Remainder ? " % " :
                    n.op==ZYDIS_MNEMONIC_SUB ? " / -" : " / ")+std::to_string(n.value)+")";
                break;
            case Kind::Compare: {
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
                else t="("+x+" ? "+y+" : "+z+")";
                break;
            case Kind::Load: {
                auto read="mem"+std::to_string(n.width)+"["+address(n.a)+"]";
                if ((direct && i==ret) || (!deferred_read.empty() && deferred_read[i]) ||
                    (g.graph.multi_exit && inline_read(i))) t=std::move(read);
                else bind(i,std::move(read));
                continue;
            }
            case Kind::Store: {
                const auto rhs=g.nodes[n.b].kind==Kind::Address && y.starts_with('(') ?
                    y.substr(1,y.size()-2) : y;
                line(n.ip,"mem"+std::to_string(n.width)+"["+address(n.a)+
                    (g.graph.multi_exit && !g.types ? "]=" : "] = ")+rhs);
                continue;
            }
            case Kind::Early: {
                // Combine consecutive exits only when the same SSA value
                // is returned. Logical OR retains left-to-right evaluation.
                if (previous_guard && guard_row+1==rows.size() &&
                    (previous_guard==n.b || (g.nodes[previous_guard].kind==Kind::Constant &&
                     g.constant(n.b,g.nodes[previous_guard].value))) &&
                    rows.back().text.size()+x.size()<120) {
                    guard_test+=" || "+x.substr(1,x.size()-2);
                    rows.back().text="if ("+guard_test+") return "+y;
                } else {
                    guard_row=rows.size();
                    previous_guard=n.b;
                    guard_test=x.substr(1,x.size()-2);
                    line(n.ip,"if "+x+" return "+y);
                }
                continue;
            }
            case Kind::Call:
                if (n.uses==1) line(n.ip,call(n));
                else if (direct && i==ret) t=call(n)+".rax";
                else bind(i,call(n)+".rax");
                continue;
            case Kind::LoopPhi:
                if (!n.b) return false;
                if (increments[i]) {
                    t="v"+std::to_string(++next);
                    line(n.ip,"u"+std::to_string(n.width)+" "+t+"="+low(n.a,n.width));
                } else bind(i,x);
                continue;
            case Kind::Snapshot:
                bind(i,x);
                continue;
            case Kind::Begin:
                line(n.ip,n.value ? "do {" : "while (true) {");
                ++indent;
                continue;
            case Kind::Guard:
                if (!rows.empty() && rows.back().text==std::string(indent-1,' ')+"while (true) {") {
                    rows.back().text=std::string(indent-1,' ')+"while "+(n.value ? "(!"+x+")" : x)+" {";
                    rows.back().rva=n.ip;
                } else line(n.ip,"if "+(n.value ? x : "(!"+x+")")+" break");
                continue;
            case Kind::End: {
                const auto &loop=g.loops[n.value];
                for (auto p:loop.order) {
                    const auto &op=g.nodes[g.nodes[p].b];
                    const auto rhs=increments[p];
                    const bool plus=op.op==ZYDIS_MNEMONIC_ADD;
                    auto update=g.constant(rhs,1) ? std::string(plus ? "++" : "--") :
                        (plus ? "+=" : "-=")+low(rhs,op.width);
                    line(op.ip,text[p]+update);
                }
                // Parallel assignment preserves a swap and updates that
                // still depend on an induction variable's previous value.
                std::string left,right;
                unsigned updated=0;
                for (auto v:loop.phis) {
                    const auto &p=g.nodes[v];
                    if (increments[v] || !p.uses || p.b==v) continue;
                    if (updated++) {left+=", ";right+=", ";}
                    left+=text[v];right+=text[p.b];
                }
                if (updated==1) line(n.ip,left+" = "+right);
                else if (updated) line(n.ip,"("+left+") = ("+right+")");
                --indent;
                line(n.ip,n.a ? "} while "+x : "}");
                continue;
            }
            case Kind::Return:
                result=x;
                line(direct ? value.ip : n.ip,"return "+x);
                continue;
            default:return false;
            }
            if (t.size()>320) return false;
            if (!n.conditional && n.kind!=Kind::Input && n.kind!=Kind::Constant && n.kind!=Kind::Compare &&
                (t.size()>96 || (n.uses>1 && (n.kind==Kind::Select || n.kind==Kind::Binary ||
                 n.kind==Kind::Divide || n.kind==Kind::Remainder))))
                bind(i,t);
        }
        if (result.empty() || indent || rows.size()>=g.code.ops.size()) return false;
        return std::all_of(rows.begin(),rows.end(),[](const auto &row){return row.text.size()<=360;});
    }
};
} // namespace

std::optional<std::string> scalar_flow(const Image &image,const FunctionCode &code,U32 entry,
                                      unsigned result_width,std::vector<NativeLine> &rows) {
    if (code.ops.size()<5 || code.ops.size()>256 || !code.switches.empty() || !code.jumps.empty() ||
        !code.transfers.empty() || code.resume_rva || !rows.empty() || !code.partial.empty()) return {};
    const auto *types=code.automatic_types ? code.automatic_types.get() : image.project.get();
    if (types) {
        const auto &locals=types->local_variables();
        if (!locals.slots.empty() || !locals.registers.empty() || types->mixed_read_names()) return {};
        for (unsigned i=0;i<6;++i) {
            const auto name=types->parameter(entry,i).name;
            if (name.size()>1 && name[0]=='v' && name[1]>='0' && name[1]<='9') return {};
        }
    }
    auto frame=ScalarFrame::find(code,image,entry,true);
    if (!frame || independent_result(code)) return {};
    Builder s{image,code,*frame,types,entry,image.sysv_abi()};
    if (!s.prepare() || !s.build(result_width)) return {};
    Renderer render{s};
    if (!render.render()) return {};
    rows=std::move(render.rows);
    return std::move(render.result);
}
} // namespace dfa::native
