// Recover finite integer series in straight-line code. A displayed series
// must expand to every lifted operation, including the final partial group.
// No training, sampling or matching a library symbol is involved.
#include "native_function.hpp"

#include <algorithm>
#include <bit>
#include <limits>
#include <numeric>
#include <unordered_map>

namespace dfa::native {
namespace {
using Word=std::uint32_t;
using Number=std::int64_t;
using U64=std::uint64_t;
using Operand=ZydisDecodedOperand;

// Node zero is an invalid value. Track copies separately on the consuming
// edge. Two reloads of the same slot share data but not source instructions.
struct Edge {
    Word id=0,link=0;
    explicit operator bool() const {return id!=0;}
};
enum class Op : unsigned char { Input,Literal,Load,Add,Sub,Xor,And,Or,Shl,Shr,Mul };
struct Node {
    Op op;
    Word pc;
    Edge a={},b={};
    U64 value=0;
    Word uses=0,name=0,depth=0;
};
struct Link { Word pc,previous; };
struct Trace {
    std::vector<Node> nodes{{}};
    std::vector<Link> links{{}};
    std::vector<Word> reads,frame;
    Word pc=0;
    Edge make(Op op,Edge a={},Edge b={},U64 value=0) {
        const auto id=static_cast<Word>(nodes.size());
        nodes.push_back({op,pc,a,b,value});
        return {id};
    }
    Edge copy(Edge from) {
        if (!from) return {};
        links.push_back({pc,from.link});
        return {from.id,static_cast<Word>(links.size()-1)};
    }
    Edge number(U64 n) {return make(Op::Literal,{},{},n);}
    Edge shift(Edge source,unsigned bits) {
        if (!source) return {};
        if (!bits) return copy(source);
        return make(Op::Shl,source,number(bits));
    }
    Edge binary(Op op,Edge a,Edge b) {
        if (!a || !b) return {};
        if (op==Op::Add && a.id==b.id && a.link==b.link) return shift(a,1);
        return make(op,a,b);
    }
};

constexpr int sp=ZYDIS_REGISTER_RSP-ZYDIS_REGISTER_RAX;
constexpr U64 forbidden=ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_BND | ZYDIS_ATTRIB_HAS_NOTRACK |
                        ZYDIS_ATTRIB_HAS_SEGMENT | ZYDIS_ATTRIB_HAS_ADDRESSSIZE;
int wide(ZydisRegister r) {
    return r>=ZYDIS_REGISTER_RAX && r<=ZYDIS_REGISTER_R15 ? int(r)-int(ZYDIS_REGISTER_RAX) : -1;
}
bool stack(const Operand &v) {
    return v.type==ZYDIS_OPERAND_TYPE_MEMORY && v.mem.base==ZYDIS_REGISTER_RSP &&
        v.mem.index==ZYDIS_REGISTER_NONE;
}

// All arithmetic is modulo 2^64. Don't silently widen 32-bit writes or
// assume that a stack address passed to a call is private.
struct Lift : Trace {
    const Image &image;
    std::array<Edge,16> reg{};
    std::array<Edge,16> entry{};
    std::unordered_map<Number,Edge> locals;
    std::vector<unsigned> saved;
    Number allocation=0;
    bool body=false,releasing=false,probe=false,probed=false;
    Word ret=0,probe_pc=0,probe_target=0,probe_arg=0;

    explicit Lift(const Image &img,std::size_t n) : image(img) {
        nodes.reserve(n*2+16);
        links.reserve(n);
        for (int i=0;i<16;++i) if (i!=sp) entry[i]=reg[i]=make(Op::Input,{},{},i);
    }
    Edge get(ZydisRegister r) const {
        const auto i=wide(r);
        return i<0 ? Edge{} : reg[i];
    }
    // Home-space slots reside above the return address, independently
    // of pushes. The SysV red zone applies only to this call-free frame.
    bool local(Number d) const {
        if (d%8) return false;
        if (d>=0 && d<allocation) return true;
        if (image.sysv_abi()) return d<0 && d>=-128;
        const auto rel=d-allocation-8*Number(saved.size());
        return rel>=8 && rel<=32;
    }
    Edge load(const Operand &v) {
        if (v.size!=64) return {};
        if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) return get(v.reg.value);
        if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.mem.index!=ZYDIS_REGISTER_NONE) return {};
        const auto d=v.mem.disp.value;
        if (stack(v)) {
            const auto i=locals.find(d);
            return i==locals.end() ? Edge{} : i->second;
        }
        const auto base=get(v.mem.base);
        if (!base || nodes[base.id].op!=Op::Input) return {};
        auto out=make(Op::Load,base,{},U64(d));
        reads.push_back(out.id);
        return out;
    }
    Edge operand(const Operand &v) {
        if (v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !v.imm.is_relative) return number(v.imm.value.u);
        return load(v);
    }
    Edge address(const Operand &v) {
        if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY) return {};
        Edge a{};
        if (v.mem.base!=ZYDIS_REGISTER_NONE) {
            a=get(v.mem.base);
            if (!a) return {};
        }
        if (v.mem.index!=ZYDIS_REGISTER_NONE) {
            auto b=get(v.mem.index);
            const unsigned scale=v.mem.scale;
            if (!b || !std::has_single_bit(scale) || scale>8) return {};
            if (scale>1) b=shift(b,std::countr_zero(scale));
            a=a ? binary(Op::Add,a,b) : b;
        }
        const auto d=v.mem.disp.value;
        if (!a) return number(U64(d));
        return d ? binary(Op::Add,a,number(U64(d))) : copy(a);
    }
    bool assign(const Operand &dst,Edge value) {
        if (!value || dst.size!=64) return false;
        if (dst.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto i=wide(dst.reg.value);
            if (i<0 || i==sp) return false;
            reg[i]=value;
        } else {
            if (!stack(dst) || !local(dst.mem.disp.value)) return false;
            locals[dst.mem.disp.value]=value;
        }
        return true;
    }
    bool step(Word ip,const ZydisDecodedInstruction &ins,const Operand *v,Word target) {
        pc=ip;
        const auto m=ins.mnemonic;
        const auto n=ins.operand_count_visible;
        if (ret || ins.address_width!=64 || (ins.attributes&forbidden) ||
            ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) return false;
        if (probe && m!=ZYDIS_MNEMONIC_SUB) return false;
        if (m==ZYDIS_MNEMONIC_RET) {
            if (n || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || allocation || !saved.empty()) return false;
            ret=ip;
            return true;
        }
        if (m==ZYDIS_MNEMONIC_ENDBR64 || m==ZYDIS_MNEMONIC_NOP) {
            frame.push_back(ip);
            return true;
        }
        if (!n) return false;
        if (m==ZYDIS_MNEMONIC_PUSH || m==ZYDIS_MNEMONIC_POP) {
            if (n!=1 || allocation || v->type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
            const auto i=wide(v->reg.value);
            if (i<0 || i==sp) return false;
            if (m==ZYDIS_MNEMONIC_PUSH) {
                if (body || releasing || reg[i].id!=entry[i].id || saved.size()>=16) return false;
                saved.push_back(i);
            } else {
                if (saved.empty() || int(saved.back())!=i) return false;
                releasing=true;
                saved.pop_back();
                reg[i]=entry[i];
            }
            frame.push_back(ip);
            return true;
        }
        if (n==2 && v->type==ZYDIS_OPERAND_TYPE_REGISTER && v->reg.value==ZYDIS_REGISTER_RSP) {
            U64 bytes=0;
            if (v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) bytes=v[1].imm.value.u;
            else if (probe && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].reg.value==ZYDIS_REGISTER_RAX &&
                     nodes[reg[0].id].op==Op::Literal) bytes=nodes[reg[0].id].value;
            if (!bytes || bytes>INT32_MAX || bytes%8 || releasing) return false;
            if (m==ZYDIS_MNEMONIC_SUB && !body && !allocation) {
                if (probe && v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
                allocation=Number(bytes);
                probe=false;
            } else if (!probe && m==ZYDIS_MNEMONIC_ADD && allocation==Number(bytes)) {
                releasing=true;
                allocation=0;
            } else return false;
            frame.push_back(ip);
            return true;
        }
        if (releasing) {
            // A compiler may finish arithmetic during the register restores.
            // No value can still be read through the released stack window.
            if (m==ZYDIS_MNEMONIC_CALL) return false;
            for (unsigned i=0;i<n;++i) if (v[i].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                                             m!=ZYDIS_MNEMONIC_LEA) return false;
        }
        if (m==ZYDIS_MNEMONIC_CALL) {
            if (probed || body || allocation || target==UINT32_MAX || n!=1 ||
                v->type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || !v->imm.is_relative ||
                nodes[reg[0].id].op!=Op::Literal || !preserved_probe_call(image,ip,target,96)) return false;
            probe=probed=true;
            probe_pc=ip;
            probe_target=target;
            probe_arg=nodes[reg[0].id].pc;
            return true;
        }
        if (n==2 && v->type==ZYDIS_OPERAND_TYPE_REGISTER) {
            if (auto val=direct_gpr_literal(ins,v)) {
                const auto i=gpr_number(v->reg.value);
                if (i<0 || i==sp) return false;
                reg[i]=number(*val);
                return true;
            }
        }
        // Register copies can be scheduled between saves. Only the
        // original value of a register may be pushed for restoration.
        if (m!=ZYDIS_MNEMONIC_MOV || n!=2 || v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER) body=true;
        if (n!=2) return false;
        if ((v->size==8 || v->size==16) && v->type==ZYDIS_OPERAND_TYPE_REGISTER &&
            v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
            (m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_OR)) {
            // The preserved bits see the identity of this operation.
            const auto id=gpr_number(v->reg.value);
            if (id<0 || id==sp) return false;
            const auto shift=v->reg.value>=ZYDIS_REGISTER_AH && v->reg.value<=ZYDIS_REGISTER_BH ? 8 : 0;
            const auto mask=((U64(1)<<v->size)-1)<<shift;
            auto value=(v[1].imm.value.u<<shift)&mask;
            if (m==ZYDIS_MNEMONIC_AND) value|=~mask;
            const auto op=m==ZYDIS_MNEMONIC_XOR ? Op::Xor : m==ZYDIS_MNEMONIC_AND ? Op::And : Op::Or;
            reg[id]=binary(op,reg[id],number(value));
            return true;
        }
        if (v->size!=64) return false;
        if (m==ZYDIS_MNEMONIC_MOV) return assign(*v,copy(operand(v[1])));
        if (m==ZYDIS_MNEMONIC_LEA) return assign(*v,address(v[1]));
        Op op;
        switch (m) {
        case ZYDIS_MNEMONIC_ADD: op=Op::Add; break;
        case ZYDIS_MNEMONIC_SUB: op=Op::Sub; break;
        case ZYDIS_MNEMONIC_XOR: op=Op::Xor; break;
        case ZYDIS_MNEMONIC_AND: op=Op::And; break;
        case ZYDIS_MNEMONIC_OR: op=Op::Or; break;
        case ZYDIS_MNEMONIC_IMUL: op=Op::Mul; break;
        case ZYDIS_MNEMONIC_SHL: case ZYDIS_MNEMONIC_SHR:
            if (v[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return false;
            op=m==ZYDIS_MNEMONIC_SHL ? Op::Shl : Op::Shr;
            break;
        default:return false;
        }
        auto a=load(*v);
        auto b=op==Op::Shl || op==Op::Shr ? number(v[1].imm.value.u&63) : operand(v[1]);
        return assign(*v,binary(op,a,b));
    }
};

// Keep integer fields separate from the operator tree. A shape comparison
// is exact, including operand order for all noncommutative operators.
struct Formula {
    std::string shape;
    std::vector<Number> fields;
    std::vector<Word> source;
    void append(Formula &&f) {
        shape+=f.shape;
        fields.insert(fields.end(),f.fields.begin(),f.fields.end());
        source.insert(source.end(),f.source.begin(),f.source.end());
    }
    void label(std::string_view name,Number index) {
        shape+=name;
        shape+="[$]";
        fields.push_back(index);
    }
    void constant(Number n) {
        shape+='$';
        fields.push_back(n);
    }
    bool operator<(const Formula &other) const {
        // Put simple references before nested expressions so that a
        // reduction can be sorted on its leading array index.
        const bool nested=shape.starts_with('('),other_nested=other.shape.starts_with('(');
        if (nested!=other_nested) return other_nested;
        return shape==other.shape ? fields<other.fields : shape<other.shape;
    }
};
char symbol(Op op) {
    switch (op) {
    case Op::Add:return '+';
    case Op::Sub:return '-';
    case Op::Xor:return '^';
    case Op::And:return '&';
    case Op::Or:return '|';
    case Op::Mul:return '*';
    default:return '?';
    }
}
bool reduction(Op op) {
    return op==Op::Xor || op==Op::Or || op==Op::And || op==Op::Add || op==Op::Mul;
}

// Infer an exact affine or rotating coordinate. Try a rotating coordinate
// only after observing its wrap. All arithmetic used to check the proposed
// coefficients fits in int64, including the longest admitted sequence.
std::optional<std::string> coordinate(std::span<const Formula> seq,std::size_t field,
                                      std::size_t stride,Number start) {
    const auto n=1+(seq.size()-1)/stride;
    const auto at=[&](std::size_t i) {return seq[i*stride].fields[field];};
    const auto first=at(0);
    std::size_t i=1;
    while (i<n && at(i)==first) ++i;
    if (i==n) return std::to_string(first);
    if (i!=1) return {};
    Number low=INT32_MAX,high=INT32_MIN;
    for (i=0;i<n;++i) {
        auto x=at(i);
        if (x<INT32_MIN || x>INT32_MAX) return {};
        low=std::min(low,x);
        high=std::max(high,x);
    }
    const auto delta=at(1)-first;
    const auto linear=[](Number factor,std::string name,Number add) {
        if (factor!=1) name=(factor==-1 ? "-" : std::to_string(factor)+"*")+name;
        if (add>0) name+='+';
        if (add) name+=std::to_string(add);
        return name;
    };
    for (i=2;i<n && at(i)==first+delta*Number(i);++i) {}
    if (i==n) return linear(delta,"i",first-delta*start);
    if (n<4) return {};
    Number step=0;
    for (i=0;i<n;++i) step=std::gcd(step,at(i)-low);
    if (!step) return {};
    const auto period=(high-low)/step+1;
    if (period>Number(n) || period<2) return {};
    for (auto d:{step,-step}) {
        auto base=d>0 ? low : high;
        const auto phase=(((first-base)/d-start)%period+period)%period;
        for (i=0;i<n && at(i)==base+d*((start+Number(i)+phase)%period);++i) {}
        if (i!=n) continue;
        std::string index=phase ? "(i+"+std::to_string(phase)+")" : "i";
        index+='%';
        index+=std::to_string(period);
        return linear(d,"("+index+")",base);
    }
    return {};
}
std::string render_formula(std::span<const Formula> seq,std::size_t stride=1,Number start=0) {
    const auto &f=seq.front();
    std::string text;
    std::size_t field=0;
    char prev=0;
    for (const auto ch:f.shape) {
        if (ch!='$') text+=ch;
        else {
            auto term=coordinate(seq,field++,stride,start);
            if (!term) return {};
            if (prev!='[' && (term->front()=='-' || term->find_first_of("+-*%")!=std::string::npos))
                text+='('+*term+')';
            else text+=*term;
        }
        prev=ch;
    }
    return text;
}
struct Run {
    std::size_t used=0;
    std::string text;
};

struct Printer {
    NativeAnswer result;
    std::size_t chars=0,folded=0;
    unsigned budget=0;
    bool line(std::string text,std::vector<Word> source) {
        if (text.empty() || source.empty() || text.size()>640 || result.lines.size()>=128 ||
            (chars+=text.size())>8192) return false;
        const auto ip=source.front();
        std::sort(source.begin(),source.end());
        source.erase(std::unique(source.begin(),source.end()),source.end());
        result.lines.push_back({ip,std::move(text)});
        result.lines.back().has_sources=true;
        const auto n=static_cast<Word>(source.size());
        result.sources.push_back({std::move(source),{n}});
        return true;
    }
    // Keep short related assignments together so a default page can show
    // the recurrence as well as its inputs. Never pack a loop body, a
    // reduction or a transfer into another statement. The group owns the
    // exact union of its individual instruction sets.
    void pack() {
        if (result.lines.size()<=default_native_limit) return;
        auto &lines=result.lines;
        auto &src=result.sources;
        const auto kind=[](std::string_view text) {
            if (text.starts_with("m[")) return 1;
            if (text.starts_with("v[")) return 2;
            if (text.starts_with("t=")) return 3;
            if (text.starts_with('r') && !text.starts_with("return") && text.find('{')==text.npos) return 4;
            return 0;
        };
        std::size_t kept=0;
        for (std::size_t i=0;i<lines.size();) {
            const auto family=kind(lines[i].text);
            auto end=i+1;
            auto &text=lines[i].text;
            while (family && end<lines.size() && kind(lines[end].text)==family &&
                   text.size()+2+lines[end].text.size()<=160) {
                text+="; ";
                text+=lines[end].text;
                auto &group=src[end].rvas;
                src[i].rvas.insert(src[i].rvas.end(),group.begin(),group.end());
                ++end;
            }
            if (end>i+1) {
                auto &merged=src[i].rvas;
                std::sort(merged.begin(),merged.end());
                merged.erase(std::unique(merged.begin(),merged.end()),merged.end());
                src[i].ends[0]=static_cast<Word>(merged.size());
            }
            if (kept!=i) {
                lines[kept]=std::move(lines[i]);
                src[kept]=std::move(src[i]);
            }
            ++kept;
            i=end;
        }
        lines.resize(kept);
        src.resize(kept);
    }
    // Short suffixes, a perturbed constant or a nonrepeating prefix are
    // allowed. Never extrapolate past a mismatched instruction.
    Run pattern(std::span<const Formula> all,std::size_t start,Op combine) {
        Run best;
        const auto max_period=std::min<std::size_t>(combine==Op::Input ? 12 : 1,all.size()/4);
        for (std::size_t period=1;period<=max_period;++period) {
            if (all[0].shape!=all[period].shape) continue;
            auto n=period;
            while (n<all.size() && all[n%period].shape==all[n].shape && budget) {
                ++n;
                --budget;
            }
            if (!budget) break;
            auto count=n/period;
            if (count<4 || count*period<=best.used) continue;
            const auto first=period==1 ? start : 0;
            const auto try_group=[&](std::size_t repeats) {
                const auto total=repeats*period;
                if (total>budget) {budget=0;return false;}
                budget-=static_cast<unsigned>(total);
                std::string text;
                const auto interval=std::to_string(first)+".."+std::to_string(first+repeats-1);
                if (combine==Op::Input) text="for i="+interval+" { ";
                else text=update(combine,start)+aggregate(combine)+"{ ";
                for (std::size_t j=0;j<period;++j) {
                    // The final term lies in the last partial period.
                    auto part=all.subspan(j,total-j);
                    auto row=render_formula(part,period,Number(first));
                    if (row.empty()) return false;
                    if (j) text+="; ";
                    text+=row;
                }
                if (combine!=Op::Input) text+=" for i="+interval;
                text+=" }";
                if (text.size()>512) return false;
                if (total>best.used || (total==best.used && text.size()<best.text.size()))
                    best={total,std::move(text)};
                return true;
            };
            if (!try_group(count) && count>4) {
                // A rotating index may first become provable at the end
                // of a period. A shorter, fully checked prefix is legal.
                std::size_t lo=3,hi=count;
                while (hi-lo>1 && budget) {
                    const auto mid=(lo+hi)/2;
                    if (try_group(mid)) lo=mid;
                    else hi=mid;
                }
            }
            if (best.used+period>=all.size()) break;
        }
        return best;
    }
    static std::string update(Op combine,std::size_t index) {
        return index ? "r"+std::string(1,symbol(combine))+"=" : "r=";
    }
    static std::string aggregate(Op combine) {
        switch (combine) {
        case Op::Xor:return "xor";
        case Op::Or:return "or";
        case Op::And:return "and";
        case Op::Mul:return "product";
        default:return "sum";
        }
    }
    bool emit(std::vector<Formula> &rows,Op combine=Op::Input) {
        for (std::size_t i=0;i<rows.size();) {
            auto rest=std::span<const Formula>(rows).subspan(i);
            auto run=pattern(rest,i,combine);
            if (!budget) return false;
            if (!run.used) {
                if (combine!=Op::Input) run.text=update(combine,i);
                run.text+=render_formula(rest.first(1));
                run.used=1;
            } else folded+=run.used;
            std::vector<Word> pc;
            for (std::size_t j=0;j<run.used;++j) {
                const auto &s=rows[i+j].source;
                pc.insert(pc.end(),s.begin(),s.end());
            }
            if (!line(std::move(run.text),std::move(pc))) return false;
            i+=run.used;
        }
        return true;
    }
};

struct Program : Printer {
    Lift &g;
    std::vector<Node> &node;
    std::size_t work;
    explicit Program(Lift &code) : g(code),node(g.nodes),work(code.nodes.size()*16) {
        budget=static_cast<unsigned>(node.size()*64);
    }
    // Mark from the live output. Reads outside the frame must still be
    // represented individually even when they use the same address.
    void mark(Edge root) {
        ++node[root.id].uses;
        for (auto i=node.size();--i;) {
            const auto &v=node[i];
            if (!v.uses) continue;
            if (v.a) ++node[v.a.id].uses;
            if (v.b) ++node[v.b.id].uses;
        }
        Word count=0;
        for (auto &v:node) {
            if (!v.uses || !v.b) continue;
            if (v.uses>1) v.name=++count;
            else v.depth=1+std::max(node[v.a.id].depth,node[v.b.id].depth);
        }
    }
    bool sources(Edge e,Formula &out) {
        for (Word i=e.link;i;i=g.links[i].previous) {
            if (!work) return false;
            --work;
            out.source.push_back(g.links[i].pc);
        }
        return true;
    }
    static std::string reg_name(U64 id) {
        return ZydisRegisterGetString(static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+id));
    }
    bool inputs() {
        if (g.probed && !line("stack probe +0x"+hex_rva(g.probe_target),{g.probe_pc,g.probe_arg})) return false;
        if (g.reads.empty()) return true;
        // Preserve read order explicitly. Distinct input addresses can use
        // their physical, element-sized offsets as the indices in m[].
        auto order=g.reads;
        std::sort(order.begin(),order.end(),[&](Word x,Word y){
            if (node[x].a.id!=node[y].a.id) return node[x].a.id<node[y].a.id;
            return Number(node[x].value)<Number(node[y].value);
        });
        for (std::size_t i=0;i<order.size();++i) {
            if (i && node[order[i-1]].a.id==node[order[i]].a.id &&
                     node[order[i-1]].value==node[order[i]].value) {
                order=g.reads;
                break;
            }
        }
        for (Word i=0;i<order.size();++i) node[order[i]].name=i+1;
        std::vector<Formula> loads;
        for (auto id:g.reads) {
            const auto &v=node[id];
            Formula f;
            f.label("m",v.name-1);
            f.shape+="=mem64["+reg_name(node[v.a.id].value)+"+";
            f.constant(Number(v.value));
            f.shape+="]";
            f.source.push_back(v.pc);
            if (!sources(v.a,f)) return false;
            loads.push_back(std::move(f));
        }
        return emit(loads);
    }
    bool flatten(Edge e,Op op,Word stop,std::vector<Edge> &parts,Formula &out) {
        std::vector<Edge> stack{e};
        while (!stack.empty()) {
            if (!work) return false;
            --work;
            const auto x=stack.back();
            stack.pop_back();
            const auto &v=node[x.id];
            if (x.id==stop || v.op!=op || v.name) parts.push_back(x);
            else {
                if (!sources(x,out)) return false;
                out.source.push_back(v.pc);
                stack.push_back(v.b);
                stack.push_back(v.a);
            }
        }
        return true;
    }
    bool term(Edge e,Formula &out,unsigned level=0,Word stop=0,bool define=false) {
        if (level>24 || !work || !sources(e,out)) return false;
        --work;
        const auto &v=node[e.id];
        if (e.id==stop) {out.shape+='t';return true;}
        if (v.op==Op::Input) {out.shape+=reg_name(v.value);return true;}
        if (v.op==Op::Load) {out.label("m",v.name-1);return true;}
        if (v.name && !define) {out.label("v",v.name-1);return true;}
        out.source.push_back(v.pc);
        if (v.op==Op::Literal) {
            out.constant(Number(v.value));
            return true;
        }
        // Normalize x*scale+disp and (x+k)<<shift by the exact modular
        // distributive law, only for an evenly divisible displacement.
        if (v.op==Op::Add) {
            auto a=v.a,b=v.b;
            if (node[b.id].op==Op::Shl) std::swap(a,b);
            const auto &shift=node[a.id];
            if (shift.op==Op::Shl && !shift.name && a.id!=stop && node[b.id].op==Op::Literal &&
                node[shift.b.id].value<63) {
                const auto s=node[shift.b.id].value;
                const auto d=Number(node[b.id].value);
                if (d%Number(U64(1)<<s)==0) {
                    if (!sources(a,out) || !sources(b,out)) return false;
                    out.source.push_back(shift.pc);
                    out.source.push_back(node[b.id].pc);
                    out.shape+="((";
                    out.constant(d/Number(U64(1)<<s));
                    out.shape+='+';
                    if (!term(shift.a,out,level+1,stop)) return false;
                    out.shape+=")<<";
                    out.constant(Number(s));
                    out.shape+=')';
                    return true;
                }
            }
        }
        if (reduction(v.op)) {
            std::vector<Edge> parts;
            if (!flatten(v.a,v.op,stop,parts,out) || !flatten(v.b,v.op,stop,parts,out) ||
                parts.size()>24) return false;
            std::vector<Formula> fields;
            for (const auto field:parts) {
                Formula f;
                if (!term(field,f,level+1,stop)) return false;
                fields.push_back(std::move(f));
            }
            std::sort(fields.begin(),fields.end());
            out.shape+='(';
            for (auto &field:fields) {
                if (&field!=&fields.front()) out.shape+=symbol(v.op);
                out.append(std::move(field));
            }
        } else {
            out.shape+='(';
            if (!term(v.a,out,level+1,stop)) return false;
            out.shape+=v.op==Op::Shl ? "<<" : v.op==Op::Shr ? ">>" : "-";
            if (!term(v.b,out,level+1,stop)) return false;
        }
        out.shape+=')';
        return true;
    }
    bool bindings() {
        std::vector<Formula> rows;
        for (Word i=1;i<node.size();++i) {
            const auto &v=node[i];
            if (!v.name || v.op==Op::Load) continue;
            Formula f;
            f.label("v",v.name-1);
            f.shape+='=';
            if (!term({i},f,0,0,true)) return false;
            rows.push_back(std::move(f));
        }
        return emit(rows);
    }
    bool reduce(Edge root,Op op) {
        // Each contribution keeps the nearest combining instruction,
        // including a reduction whose destination was a stack slot.
        struct Part { Edge edge; Formula data; };
        std::vector<Part> pending{{root,{}}};
        std::vector<Formula> rows;
        while (!pending.empty()) {
            auto part=std::move(pending.back());
            pending.pop_back();
            auto &f=part.data;
            const auto &v=node[part.edge.id];
            if (v.op!=op || v.name) {
                if (!term(part.edge,f)) return false;
                rows.push_back(std::move(f));
                continue;
            }
            if (!sources(part.edge,f)) return false;
            f.source.push_back(v.pc);
            auto a=v.a,b=v.b;
            if (node[a.id].depth<node[b.id].depth) std::swap(a,b);
            Formula next;
            next.source.push_back(v.pc);
            pending.push_back({a,std::move(next)});
            pending.push_back({b,std::move(f)});
        }
        std::sort(rows.begin(),rows.end());
        g.frame.insert(g.frame.begin(),g.ret);
        return emit(rows,op) && line("return r",std::move(g.frame));
    }
    // Peel the longest single-use chain. Every remaining input must have
    // a closed local expression or refer to an earlier shared binding.
    bool chain(Edge root) {
        std::vector<Formula> updates;
        auto x=root;
        while (node[x.id].depth>2) {
            const auto &v=node[x.id];
            Edge dep=node[v.a.id].depth>=node[v.b.id].depth ? v.a : v.b;
            if (!dep || !node[dep.id].depth || node[dep.id].name) return false;
            Formula f;
            f.shape="t=";
            if (!term(x,f,0,dep.id)) return false;
            updates.push_back(std::move(f));
            x={dep.id};
        }
        std::reverse(updates.begin(),updates.end());
        Formula first;
        if (!term(x,first)) return false;
        auto text="t="+render_formula(std::span(&first,1));
        first.source.insert(first.source.end(),g.frame.begin(),g.frame.end());
        return line(std::move(text),std::move(first.source)) &&
            emit(updates) && line("return t",{g.ret});
    }
    bool build() {
        const auto root=g.reg[0];
        if (!g.ret || !root || !node[root.id].b) return false;
        const auto preserved=g.image.sysv_abi() ? 0xf028u : 0xf0e8u;
        for (unsigned i=0;i<16;++i) if ((preserved&(1u<<i)) && g.reg[i].id!=g.entry[i].id) return false;
        mark(root);
        if (!inputs() || !bindings()) return false;
        bool ok=false;
        const auto &v=node[root.id];
        if (v.depth>=12) {
            std::vector<Edge> parts;
            Formula f;
            if (reduction(v.op) && !flatten(root,v.op,0,parts,f)) return false;
            ok=parts.size()>=12 ? reduce(root,v.op) : chain(root);
        } else {
            Formula f;
            if (!term(root,f)) return false;
            auto text="return "+render_formula(std::span(&f,1));
            f.source.push_back(g.ret);
            f.source.insert(f.source.end(),g.frame.begin(),g.frame.end());
            ok=line(std::move(text),std::move(f.source));
        }
        if (!ok || folded<12 || chars>=node.size()*3) return false;
        pack();
        result.scope="pseudo-C; RAX result, u64 wrap";
        if (!g.locals.empty() || g.probed) result.scope+=g.image.sysv_abi() ?
            "; assumes private SysV frame" : "; assumes private Win64 frame";
        return true;
    }
};

constexpr std::size_t minimum=64,maximum=32768;
bool can_try(const Image &image,std::size_t n,FlowRange range) {
    return n>=minimum && n<=maximum && !image.project && range.end &&
        !image.go_code(range.start) && !image.vectorcall_entry(range.start);
}

std::unique_ptr<NativeAnswer> analyze(const Image &image,FlowRange range,const FlowListing &listing) {
    const auto &ops=listing.ops;
    if (!can_try(image,ops.size(),range) || listing.overlapping || !listing.partial.empty() || listing.resume ||
        listing.apx || !listing.switches.empty() || !listing.jumps.empty() || !listing.call_entries.empty() ||
        !listing.transfers.empty() || listing.conditional_jump || ops.front().ip!=range.start ||
        ops.back().flow!=Flow::Stop) return {};
    const auto last=U64(ops.back().ip)+ops.back().length;
    if (last>*range.end || !image.loader_unchanged(range.start,static_cast<unsigned>(last-range.start))) return {};
    U64 next=range.start;
    for (const auto &op:ops) {
        if (op.ip!=next || (op.flow!=Flow::Next && op.flow!=Flow::Stop && op.flow!=Flow::Call)) return {};
        next+=op.length;
    }
    Lift lift(image,ops.size());
    FunctionOp op;
    for (const auto &item:ops) {
        if (!intel_decoder().read(image.at(item.ip,true),op.ins,op.ops) || op.ins.length!=item.length ||
            !lift.step(item.ip,op.ins,op.ops,item.target)) return {};
    }
    Program program(lift);
    if (!program.build()) return {};
    return std::make_unique<NativeAnswer>(std::move(program.result));
}
std::unique_ptr<NativeAnswer> analyze(const Image &image,FlowRange range,const FunctionCode &code) {
    if (!can_try(image,code.ops.size(),range) || code.overlap || code.inferred || code.fragment ||
        !code.partial.empty() || code.resume_rva || !code.switches.empty() || !code.jumps.empty() ||
        !code.transfers.empty() || code.conditional_jump || !code.operand_names.empty() ||
        code.ops.begin()->first!=range.start || code.ops.rbegin()->second.ins.mnemonic!=ZYDIS_MNEMONIC_RET)
        return {};
    const auto &[pc,ret]=*code.ops.rbegin();
    const auto last=U64(pc)+ret.ins.length;
    if (last>*range.end || !image.loader_unchanged(range.start,static_cast<unsigned>(last-range.start))) return {};
    Lift lift(image,code.ops.size());
    U64 next=range.start;
    for (const auto &[ip,v]:code.ops) {
        if (ip!=next || v.incoming || v.non_branch_entry || v.names || v.no_return ||
            !lift.step(ip,v.ins,v.ops,v.direct.value_or(UINT32_MAX))) return {};
        next+=v.ins.length;
    }
    Program program(lift);
    if (!program.build()) return {};
    return std::make_unique<NativeAnswer>(std::move(program.result));
}

template <class Code>
std::optional<NativeAnswer> render_series(SeriesView &view,const Image &image,FlowRange range,const Code &code,
                                          Word limit,Word skip,BodyFormat format) {
    if (format.require_call || (!format.focus_source && format.call_site!=UINT32_MAX)) return {};
    if (!view.checked) {
        view.plan=analyze(image,range,code);
        view.checked=true;
    }
    if (!view.plan) return {};
    const auto &p=*view.plan;
    NativeAnswer page;
    auto first=std::min<std::size_t>(skip,p.lines.size());
    if (format.focus_source && !skip && limit) {
        for (std::size_t i=0;i<p.sources.size() && i<p.lines.size();++i) {
            const auto &origins=p.sources[i].rvas;
            if (std::ranges::find(origins,format.call_site)==origins.end()) continue;
            first=i/limit*limit;
            if (first) page.selected_page_skip=static_cast<Word>(first);
            break;
        }
    }
    const auto end=first+std::min<std::size_t>(limit,p.lines.size()-first);
    page.scope=p.scope;
    page.limited=end<p.lines.size();
    page.lines.assign(p.lines.begin()+first,p.lines.begin()+end);
    if (format.source_map) page.sources.assign(p.sources.begin()+first,p.sources.begin()+end);
    else for (auto &line:page.lines) line.has_sources=false;
    return page;
}
} // namespace

std::optional<NativeAnswer> SeriesView::page(const Image &image,FlowRange range,const FunctionCode &code,
                                              Word limit,Word skip,BodyFormat format) {
    return render_series(*this,image,range,code,limit,skip,format);
}
std::optional<NativeAnswer> SeriesView::page(const Image &image,FlowRange range,const FlowListing &listing,
                                              Word limit,Word skip,BodyFormat format) {
    return render_series(*this,image,range,listing,limit,skip,format);
}
std::size_t SeriesView::storage_bytes() const {
    if (!plan) return 0;
    std::size_t total=sizeof(*plan)+plan->scope.capacity()+plan->lines.capacity()*sizeof(NativeLine)+
        plan->sources.capacity()*sizeof(NativeSourceMap);
    for (const auto &line:plan->lines) total+=line.text.capacity();
    for (const auto &group:plan->sources) total+=(group.rvas.capacity()+group.ends.capacity())*sizeof(Word);
    return total;
}
} // namespace dfa::native
