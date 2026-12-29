#pragma once
#include "native_function.hpp"
#include "native_value_bits.hpp"
#include <map>

namespace dfa::native::layout_detail {
// Track the low bits reaching each physical store, without changing
// the store width, order, or count. A lane is either a constant, one
// source bit, or the XOR of up to three terms. This handles disjoint OR
// packs and x ^ ((x ^ input) & mask). Every unsupported expression
// and every separate memory read receives a distinct opaque identity.
class BitWrites {
    using U32=std::uint32_t;
    using U64=std::uint64_t;
    using Op=ZydisDecodedOperand;
    struct Lane {
        U32 a=0,b=0,c=0;
        bool operator==(const Lane &) const=default;
    };
    using Word=std::array<Lane,64>;
    struct Store {
        unsigned width;
        Word data;
    };
    std::map<U32,Store> writes;
    struct Load { U32 ip; unsigned width; };
    std::map<U32,Load> loads;
    static constexpr Lane one{1,0,0};
    static constexpr U32 first=2;
    static constexpr bool known(Lane x) {return !x.b && !x.c && x.a<=1;}
public:
    struct Input {
        std::string_view name;
        unsigned bits;
    };
private:
    std::vector<Input> inputs;

    struct State {
        std::span<const Input> inputs;
        std::map<U32,Load> &loads;
        U32 pc=0;
        std::array<Word,16> regs;
        U32 opaque;
        bool stack;
        State(std::span<const Input> args,std::span<const ZydisRegister> ids,bool win,
              std::map<U32,Load> &reads)
            :inputs(args),loads(reads),opaque(first+64*U32(args.size())),stack(win) {
            for (auto &reg:regs) reg=fresh();
            for (unsigned i=0;i<ids.size() && i<inputs.size();++i)
                regs[gpr_number(ids[i])]=parameter(i);
        }
        Lane term() {return {opaque++};}
        Word fresh() {
            Word w;
            for (auto &x:w) x=term();
            return w;
        }
        Word parameter(unsigned index) {
            auto w=fresh();
            if (index<inputs.size() && inputs[index].bits<=64 && !inputs[index].name.empty())
                for (unsigned i=0;i<inputs[index].bits;++i) w[i]={first+64*index+i};
            return w;
        }
        static Word literal(U64 n) {
            Word w{};
            for (unsigned i=0;i<64;++i) if ((n>>i)&1) w[i]=one;
            return w;
        }
        Lane combine(ZydisMnemonic m,Lane a,Lane b) {
            if (m==ZYDIS_MNEMONIC_AND) {
                if (!a.a || !b.a) return {};
                if (a==one || a==b) return b;
                if (b==one) return a;
                return term();
            }
            if (!a.a) return b;
            if (!b.a) return a;
            if (m==ZYDIS_MNEMONIC_OR) {
                if (a==one || b==one) return one;
                return a==b ? a : term();
            }
            if (a==b) return {};
            U32 ids[]{a.a,a.b,a.c,b.a,b.b,b.c};
            for (unsigned i=0;i+1<std::size(ids);++i) if (ids[i])
                for (unsigned j=i+1;j<std::size(ids);++j) if (ids[i]==ids[j]) {
                    ids[i]=ids[j]=0;
                    break;
                }
            Lane out;
            for (auto id:ids) if (id) {
                if (!out.a) out.a=id;
                else if (!out.b) out.b=id;
                else if (!out.c) out.c=id;
                else return term();
            }
            if (out.b && out.a>out.b) std::swap(out.a,out.b);
            if (out.c && out.b>out.c) std::swap(out.b,out.c);
            if (out.b && out.a>out.b) std::swap(out.a,out.b);
            return out;
        }
        Word add(Word a,const Word &b) {
            bool carry=false;
            for (unsigned i=0;i<64;++i) {
                const bool both=a[i].a && b[i].a;
                a[i]=carry ? term() : combine(ZYDIS_MNEMONIC_XOR,a[i],b[i]);
                carry|=both;
            }
            return a;
        }
        Word source(const Op &a) {
            if (a.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) return literal(a.imm.value.u);
            if (a.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const int id=gpr_number(a.reg.value);
                if (id<0) return fresh();
                auto w=regs[id];
                if (fixed_width::byte_shift(a.reg.value)) std::copy_n(w.begin()+8,8,w.begin());
                return w;
            }
            // Only an untouched entry frame is eligible. In particular,
            // a home write or a possible alias blocks a later reload.
            if (stack && a.type==ZYDIS_OPERAND_TYPE_MEMORY && a.mem.base==ZYDIS_REGISTER_RSP &&
                a.mem.segment==ZYDIS_REGISTER_SS && a.mem.index==ZYDIS_REGISTER_NONE &&
                a.mem.disp.value>=40 && !(a.mem.disp.value%8) && a.mem.disp.value/8<=std::int64_t(inputs.size()))
                return parameter(unsigned(a.mem.disp.value/8-1));
            if (a.type==ZYDIS_OPERAND_TYPE_MEMORY && (a.actions&ZYDIS_OPERAND_ACTION_READ) &&
                a.size && a.size<=64) {
                auto w=fresh();
                loads.emplace(w[0].a,Load{pc,a.size});
                return w;
            }
            return fresh();
        }
        Word address(const Op &v) {
            auto out=literal(U64(v.mem.disp.value));
            if (v.mem.base!=ZYDIS_REGISTER_NONE) {
                const auto id=gpr_number(v.mem.base);
                if (id<0) return fresh();
                out=add(out,regs[id]);
            }
            if (v.mem.index!=ZYDIS_REGISTER_NONE) {
                const auto id=gpr_number(v.mem.index);
                if (id<0 || !std::has_single_bit(unsigned(v.mem.scale))) return fresh();
                const unsigned amount=std::countr_zero(unsigned(v.mem.scale));
                Word scaled{};
                std::copy_n(regs[id].begin(),64-amount,scaled.begin()+amount);
                out=add(out,scaled);
            }
            return out;
        }
        bool step(const FunctionOp &op,Store &store) {
            const auto &ins=op.ins;
            const auto m=ins.mnemonic;
            if (m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_ENDBR64) return true;
            if (ins.operand_count_visible!=2 || ins.address_width!=64 ||
                ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
                (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) return false;
            if (m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST) return true;
            const auto &dst=op.ops[0],&src=op.ops[1];
            const unsigned n=dst.size;
            if (n!=8 && n!=16 && n!=32 && n!=64) return false;
            const bool memory=dst.type==ZYDIS_OPERAND_TYPE_MEMORY;
            const auto id=dst.type==ZYDIS_OPERAND_TYPE_REGISTER ? gpr_number(dst.reg.value) : -1;
            if ((!memory && id<0) || id==4 || !(dst.actions&ZYDIS_OPERAND_ACTION_WRITE)) return false;
            Word w;
            if (m==ZYDIS_MNEMONIC_MOV) w=source(src);
            else if (m==ZYDIS_MNEMONIC_LEA && src.type==ZYDIS_OPERAND_TYPE_MEMORY) w=address(src);
            else if ((m==ZYDIS_MNEMONIC_MOVZX || m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD) &&
                     src.size && src.size<n) {
                w=source(src);
                const auto fill=m==ZYDIS_MNEMONIC_MOVZX ? Lane{} : w[src.size-1];
                std::fill(w.begin()+src.size,w.begin()+n,fill);
            } else if (m==ZYDIS_MNEMONIC_SHL || m==ZYDIS_MNEMONIC_SHR || m==ZYDIS_MNEMONIC_SAR) {
                if (src.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return false;
                const unsigned k=unsigned(src.imm.value.u)&(n==64 ? 63u : 31u);
                if (!k || k>=n) return false;
                const auto old=source(dst);
                for (unsigned i=0;i<n;++i) {
                    if (m==ZYDIS_MNEMONIC_SHL) w[i]=i>=k ? old[i-k] : Lane{};
                    else w[i]=i+k<n ? old[i+k] : m==ZYDIS_MNEMONIC_SAR ? old[n-1] : Lane{};
                }
            } else if (m==ZYDIS_MNEMONIC_ADD) w=add(source(dst),source(src));
            else if (m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_XOR) {
                w=source(dst);
                const auto other=source(src);
                for (unsigned i=0;i<n;++i) w[i]=combine(m,w[i],other[i]);
            } else return false;
            if (memory) {
                store={n,w};
                stack=false;
            } else {
                const unsigned shift=fixed_width::byte_shift(dst.reg.value);
                if (shift+n>64) return false;
                std::copy_n(w.begin(),n,regs[id].begin()+shift);
                if (n==32) std::fill(regs[id].begin()+32,regs[id].end(),Lane{});
            }
            return true;
        }
    };

    std::string projection(const Word &data,unsigned at,unsigned width) const {
        const auto p=data[at];
        if (known(p)) {
            U64 literal=0;
            for (unsigned i=0;i<width;++i) {
                if (!known(data[at+i])) return {};
                literal|=U64(data[at+i].a)<<i;
            }
            return std::to_string(literal);
        }
        if (p.a<first) return {};
        const auto index=(p.a-first)/64,lo=(p.a-first)%64;
        if (index>=inputs.size() || lo+width>inputs[index].bits) return {};
        for (unsigned i=1;i<width;++i) {
            const Lane expected{p.a+i,p.b ? p.b+i : 0u,p.c ? p.c+i : 0u};
            if (data[at+i]!=expected) return {};
        }
        const auto slice=[&](unsigned start,unsigned count) {
            if (!start && width==count) return std::string{};
            auto text="["+std::to_string(start);
            if (width>1) text+=".."+std::to_string(start+width-1);
            return text+"]";
        };
        std::string name=std::string(inputs[index].name)+slice(lo,inputs[index].bits);
        // A compiler may read the same storage twice around a mask.
        // Keep both physical reads in the expression. Neither a debug
        // name nor a common address proves their contents identical.
        for (const auto id:{p.b,p.c}) if (id) {
            const auto it=loads.upper_bound(id);
            if (it==loads.begin()) return {};
            const auto &[base,read]=*std::prev(it);
            if (id-base>=read.width || id-base+width>read.width) return {};
            name+="^load"+std::to_string(read.width)+"@+"+hex_rva(read.ip)+slice(id-base,read.width);
        }
        return name;
    }
public:
    BitWrites(const Image &image,const FunctionCode &code,std::span<const ZydisRegister> ids,
              std::vector<Input> parameters,U32 entry)
        :inputs(std::move(parameters)) {
        State state(inputs,ids,!image.sysv_abi(),loads);
        auto next=std::uint64_t(entry);
        unsigned work=4096;
        for (const auto &[ip,op]:code.ops) {
            if (ip!=next || op.non_branch_entry || op.incoming || op.remote_label || op.indirect_entry ||
                op.no_return || op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE ||
                !image.loader_unchanged(ip,op.ins.length)) break;
            const auto cost=1u+(op.ins.operand_count_visible ? op.ops[0].size/8u : 0u);
            if (cost>work) break;
            work-=cost;
            Store store{};
            state.pc=ip;
            if (!state.step(op,store)) break;
            if (store.width) writes.emplace(ip,store);
            next+=op.ins.length;
        }
    }
    std::string describe(U32 ip,U64 begin,unsigned bits,const auto &members) const {
        const auto found=writes.find(ip);
        if (found==writes.end() || found->second.width!=bits) return {};
        std::string result;
        for (auto it=members.lower_bound(begin);it!=members.end() && it->first<begin+bits;++it) {
            const auto &[offset,part]=*it;
            if (!part.width || offset+part.width>begin+bits) continue;
            const auto value=projection(found->second.data,unsigned(offset-begin),part.width);
            if (value.empty()) continue;
            if (!result.empty()) result+=", ";
            result+=part.name+"="+value;
        }
        return result;
    }
};
} // namespace dfa::native::layout_detail
