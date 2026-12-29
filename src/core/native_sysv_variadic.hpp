#pragma once
#include "native_entry_reads.hpp"
#include <map>

namespace dfa::native::sysv_detail {
// A call-specific proof for the AMD64 register-save area. A conditional
// spill is not a consumer. Count a saved register only at a later,
// independently located load. AL is a bound, never an argument count.
// Every taken edge below depends solely on complete constants at this
// call site. A branch depending on an actual argument remains open.
class VariadicPath {
    using U8=std::uint8_t;
    using U32=std::uint32_t;
    using U64=std::uint64_t;
    using Ins=ZydisDecodedInstruction;
    using Op=ZydisDecodedOperand;
    using Slots=std::array<std::optional<U64>,16>;
public:
    struct Result {
        std::array<U8,24> reads{};
        std::map<U32,U8> stack;
    };
private:
    struct Value {
        enum Kind { Unknown, Number, Stack, Thread, Saved } kind=Unknown;
        U64 bits=0;
        static Value number(U64 n) {return {Number,n};}
        Value slice(unsigned width,unsigned shift=0) const {
            if (kind==Number) return number((bits>>shift)&fixed_width::low(width));
            return width==64 && !shift ? *this : Value{};
        }
        Value add(Value b) const {
            if (kind==Number && b.kind==Number) return number(bits+b.bits);
            if ((kind==Stack && b.kind==Number) || (kind==Number && b.kind==Stack))
                return {Stack,bits+b.bits};
            return {};
        }
        std::optional<int> offset() const {
            const auto x=std::bit_cast<std::int64_t>(bits);
            if (kind!=Stack || x<INT32_MIN/2 || x>INT32_MAX/2) return {};
            return int(x);
        }
    };
    struct Cell {
        unsigned serial;
        int start;
        Value value;
    };
    struct Predicate {
        unsigned width;
        U64 a,b;
    };
    const Image &image;
    const Slots &constants;
    unsigned &remaining;
    unsigned generation=0;
    std::map<int,Cell> frame;
    std::map<U32,U8> seen;
    std::array<Value,16> reg{};
    EntryReads reader{true};
    EntryReads::Live live;
    Result result;
    std::optional<Predicate> predicate;
    std::optional<int> saves;
    U32 gate=0;
    U8 al;
    bool pushed=false,checking=false,guarded=false,consumed=false;

    bool spend(unsigned n=1) {
        if (remaining<n) {remaining=0;return false;}
        remaining-=n;
        return true;
    }
    Value address(const Op &a) const {
        auto x=Value::number(U64(a.mem.disp.value));
        if (a.mem.base!=ZYDIS_REGISTER_NONE) {
            const int id=gpr_number(a.mem.base);
            if (id<0) return {};
            x=x.add(reg[id]);
        }
        if (a.mem.index!=ZYDIS_REGISTER_NONE) {
            const int id=gpr_number(a.mem.index);
            if (id<0) return {};
            auto index=reg[id];
            if (a.mem.scale!=1) {
                if (index.kind!=Value::Number || !a.mem.scale) return {};
                index.bits*=a.mem.scale;
            }
            x=x.add(index);
        }
        return x;
    }
    bool read(const Op &a,Value &out) {
        if (a.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            out=Value::number(a.imm.value.u);
            return true;
        }
        if (a.size!=8 && a.size!=16 && a.size!=32 && a.size!=64) return false;
        if (a.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const int id=gpr_number(a.reg.value);
            if (id<0) return false;
            out=reg[id].slice(a.size,fixed_width::byte_shift(a.reg.value));
            return true;
        }
        if (a.type!=ZYDIS_OPERAND_TYPE_MEMORY || a.mem.type!=ZYDIS_MEMOP_TYPE_MEM) return false;
        if (a.mem.segment==ZYDIS_REGISTER_FS && a.size==64 &&
            a.mem.base==ZYDIS_REGISTER_NONE && a.mem.index==ZYDIS_REGISTER_NONE) {
            // The same TLS word is stable along a call-free path
            // whose only writes are inside the private frame.
            out={Value::Thread,U64(a.mem.disp.value)};
            return true;
        }
        if (a.mem.segment!=ZYDIS_REGISTER_SS && a.mem.segment!=ZYDIS_REGISTER_DS) return false;
        const auto at=address(a).offset();
        const int bytes=a.size/8;
        if (!at || !spend(bytes)) return false;
        if (*at>=8 && !(*at%8)) {
            auto &bits=result.stack[U32(*at-8)];
            bits=std::max(bits,U8(a.size));
            out={};
            return true;
        }
        if (*at+bytes>0 || *at<*reg[4].offset()-128) return false;
        const auto first=frame.find(*at);
        if (first==frame.end()) return false;
        const auto &slot=first->second;
        for (int i=1;i<bytes;++i) {
            const auto it=frame.find(*at+i);
            if (it==frame.end() || it->second.serial!=slot.serial) return false;
        }
        const auto value=slot.value;
        if (value.kind!=Value::Saved) {
            if (*at!=slot.start && value.kind!=Value::Number) return false;
            out=value.slice(a.size,unsigned(*at-slot.start)*8);
            return true;
        }
        if (*at!=slot.start) return false;
        const auto id=unsigned(value.bits);
        if (id>=16) {
            if (id-16>=al || a.size<32) return false;
            result.reads[id]|=a.size==64 ? 3 : 1;
            consumed=true;
        } else {
            result.reads[id]|=U8((1u<<bytes)-1);
            if (!al) consumed=true;
        }
        out=id<16 && constants[id] ? Value::number(*constants[id]).slice(a.size) : Value{};
        return true;
    }
    bool store(const Ins &ins,const Op *v,int &spill) {
        const auto &a=v[0],&b=v[1];
        if (a.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
            (a.mem.segment!=ZYDIS_REGISTER_SS && a.mem.segment!=ZYDIS_REGISTER_DS) ||
            a.actions!=ZYDIS_OPERAND_ACTION_WRITE || !a.size || a.size%8) return false;
        const auto at=address(a).offset();
        const int bytes=a.size/8;
        if (!at || *at+bytes>(pushed ? -8 : 0) || *at<*reg[4].offset()-128 || !spend(bytes)) return false;
        Value x;
        if (gate) {
            if (a.size!=128 || b.type!=ZYDIS_OPERAND_TYPE_REGISTER || b.size!=128 ||
                !xmm_full_copy(ins) || !xmm_store_copy(ins,v)) return false;
            const auto id=xmm_id(b.reg.value);
            if (id<0 || id>=8 || live[16+id]!=15 || (*at+8)%16) return false;
            // Contiguous 16-byte cells, indexed from XMM0, even if
            // the prologue first stored an integer or a named float.
            const auto start=*at-16*id;
            if (saves && *saves!=start) return false;
            saves=start;
            spill=16+id;
            // A zero AL selects the edge around these instructions.
            // Check their complete shape, without creating any cells
            // or taking any vector read from the untaken edge.
            if (!al) return true;
        } else {
            if (ins.mnemonic!=ZYDIS_MNEMONIC_MOV || a.size>64 || !read(b,x)) return false;
            if (a.size==64 && b.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const int id=gpr_number(b.reg.value);
                if (id>=0 && live[id]==255 &&
                    std::ranges::find(EntryReads::unix_regs,unsigned(id))!=EntryReads::unix_regs.end())
                    spill=id;
            }
            if (a.size<64) x=x.slice(a.size);
        }
        if (spill>=0) x={Value::Saved,U64(spill)};
        const Cell cell{++generation,*at,x};
        for (int i=0;i<bytes;++i) frame.insert_or_assign(*at+i,cell);
        return true;
    }

    bool ordinary(U32 ip,const Ins &ins,const Op *v) {
        const auto m=ins.mnemonic;
        const auto n=ins.operand_count_visible;
        predicate.reset();
        if (m==ZYDIS_MNEMONIC_ENDBR64 || m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_VZEROUPPER)
            return true;
        int spill=-1;
        const bool storing=n==2 && v[0].type==ZYDIS_OPERAND_TYPE_MEMORY;
        if (gate && !storing) return false;
        if (storing && !store(ins,v,spill)) return false;
        const bool check=m==ZYDIS_MNEMONIC_TEST && n==2 &&
            v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && v[0].reg.value==ZYDIS_REGISTER_AL &&
            v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].reg.value==ZYDIS_REGISTER_AL && (live[0]&1);
        EntryReads::Registers reads;
        if (!reader.inspect(image,{ip,UINT32_MAX,ins.length},live,ins,v,&reads)) return false;
        for (unsigned i=0;i<reads.count;++i) {
            const auto &use=reads.uses[i];
            if ((spill==int(use.id) && use.index==1) || (!use.id && check)) continue;
            if (use.id==0 || use.id==10 || use.id==11 || use.id>=result.reads.size()) return false;
            result.reads[use.id]|=U8(use.live);
        }
        if (storing) return true;
        if (check) {checking=true;return !guarded;}
        if (m==ZYDIS_MNEMONIC_PUSH || m==ZYDIS_MNEMONIC_POP || m==ZYDIS_MNEMONIC_LEAVE) {
            if (ins.operand_width!=64 || (m!=ZYDIS_MNEMONIC_LEAVE && (n!=1 ||
                v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || v[0].reg.value!=ZYDIS_REGISTER_RBP))) return false;
            if (m==ZYDIS_MNEMONIC_PUSH) {
                if (pushed || reg[4].bits) return false;
                reg[4]={Value::Stack,U64(-8)};
                pushed=true;
            } else {
                if (!pushed || reg[m==ZYDIS_MNEMONIC_LEAVE ? 5 : 4].offset()!=-8) return false;
                reg[4]={Value::Stack,0};
                reg[5]={};
                pushed=false;
            }
            return true;
        }
        if (!n || v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
        if (xmm_id(v[0].reg.value)>=0) {
            const auto write=xmm_write(ins,v,15);
            if (n<2 || n>3 || v[0].reg.value>ZYDIS_REGISTER_XMM31 || !write.known || write.masked)
                return false;
            Value ignored;
            for (unsigned i=1;i<n;++i)
                if (v[i].type==ZYDIS_OPERAND_TYPE_MEMORY && !read(v[i],ignored)) return false;
            return true;
        }
        const int id=gpr_number(v[0].reg.value);
        if (id<0 || n>2) return false;
        const unsigned width=v[0].size;
        if (m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST) {
            Value a,b;
            if (n!=2 || !read(v[0],a) || !read(v[1],b) ||
                a.kind!=Value::Number || b.kind!=Value::Number) return false;
            const bool test=m==ZYDIS_MNEMONIC_TEST;
            predicate=Predicate{width,test ? a.bits&b.bits : a.bits,test ? 0 : b.bits};
            return true;
        }
        if (width!=32 && width!=64) return false;
        const auto before=reg[id].slice(width);
        Value x;
        if (auto number=direct_gpr_literal(ins,v)) x=Value::number(*number);
        else if (m==ZYDIS_MNEMONIC_LEA && n==2 && v[1].type==ZYDIS_OPERAND_TYPE_MEMORY) x=address(v[1]);
        else if (n==1 && (m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC))
            x=before.add(Value::number(m==ZYDIS_MNEMONIC_INC ? 1 : UINT64_MAX));
        else {
            Value b;
            if (n!=2 || !read(v[1],b)) return false;
            if (m==ZYDIS_MNEMONIC_MOV) x=b;
            else if (m==ZYDIS_MNEMONIC_ADD) x=before.add(b);
            else if (m==ZYDIS_MNEMONIC_SUB) {
                if (b.kind==Value::Number) x=before.add(Value::number(0-b.bits));
                if (before.kind==Value::Thread && b.kind==Value::Thread && before.bits==b.bits) {
                    x=Value::number(0);
                    predicate=Predicate{width,0,0};
                }
            } else return false;
        }
        reg[id]=x.slice(width);
        const auto sp=reg[4].offset();
        return sp && *sp<=(pushed ? -8 : 0) && !(*sp%8);
    }
    bool branch(U32 &ip,const Ins &ins,const Op *v) {
        if (gate || ins.operand_count_visible!=1 || v[0].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
            !v[0].imm.is_relative || !ins.raw.imm[0].is_relative) return false;
        const auto destination=std::int64_t(ip)+v[0].imm.value.s;
        if (destination<0 || destination>UINT32_MAX) return false;
        if (checking) {
            if (ins.mnemonic!=ZYDIS_MNEMONIC_JZ || destination<=ip) return false;
            gate=U32(destination);
            checking=false;
            guarded=true;
            return true;
        }
        if (ins.mnemonic==ZYDIS_MNEMONIC_JMP) {ip=U32(destination);return true;}
        if (!predicate || !((ins.opcode_map==ZYDIS_OPCODE_MAP_DEFAULT && (ins.opcode&0xf0)==0x70) ||
            (ins.opcode_map==ZYDIS_OPCODE_MAP_0F && (ins.opcode&0xf0)==0x80))) return false;
        const auto cc=unsigned(ins.opcode&15);
        if (!(cc>=2 && cc<=7) && cc<12) return false;
        const auto [width,a,b]=*predicate;
        if (!fixed_width::Bound(cc,width,0,b,nullptr).apply(fixed_width::Facts::exact(a)).is_bottom())
            ip=U32(destination);
        predicate.reset();
        return true;
    }
public:
    VariadicPath(const Image &image,const Slots &constants,unsigned &remaining,U8 al)
        :image(image),constants(constants),remaining(remaining),live(reader.initial()),al(al) {
        for (auto id:EntryReads::unix_regs)
            if (constants[id]) reg[id]=Value::number(*constants[id]);
        live[0]=live[10]=live[11]=255;
        reg[4]={Value::Stack,0};
    }
    std::optional<Result> inspect(U32 entry) {
        if (al>8 || !spend(4) || image.go_code(entry) ||
            (image.has_entry() && entry==image.pe.entry_rva)) return {};
        const auto range=image.function_range(entry);
        if (!range || range->first!=entry) return {};
        U32 ip=entry;
        while (ip>=entry && ip<range->second && spend()) {
            Ins ins;
            Op v[ZYDIS_MAX_OPERAND_COUNT];
            if (!intel_decoder().read_data(image.at(ip,true),ins,v) || ins.length>range->second-ip ||
                ins.address_width!=64 ||
                ins.meta.branch_type==ZYDIS_BRANCH_TYPE_FAR ||
                (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_BND|ZYDIS_ATTRIB_HAS_NOTRACK))) return {};
            if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
                ins.mnemonic!=ZYDIS_MNEMONIC_VZEROUPPER) {
                if ((ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_VEX && ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_EVEX) ||
                    ins.operand_count_visible<2 || v[0].size>128 || ins.avx.vector_length!=128 ||
                    (v[0].type!=ZYDIS_OPERAND_TYPE_MEMORY && (v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                        xmm_id(v[0].reg.value)<0))) return {};
                if (ins.encoding==ZYDIS_INSTRUCTION_ENCODING_EVEX) {
                    // Zydis exposes the disabled EVEX mask as K0.
                    // A real mask can change the saved bytes or lanes.
                    if (ins.avx.mask.reg!=ZYDIS_REGISTER_K0 || ins.operand_count_visible<3 ||
                        v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || v[1].reg.value!=ZYDIS_REGISTER_K0) return {};
                    for (unsigned i=2;i<ins.operand_count;++i) v[i-1]=v[i];
                    --ins.operand_count;
                    --ins.operand_count_visible;
                }
            }
            const auto [it,added]=seen.try_emplace(ip,ins.length);
            if (added) {
                if (!image.loader_unchanged(ip,ins.length)) return {};
                const auto next=std::next(it);
                if (next!=seen.end() && ip+ins.length>next->first) return {};
                if (it!=seen.begin()) {
                    const auto prev=std::prev(it);
                    if (prev->first+prev->second>ip) return {};
                }
            }
            if (gate && ip==gate) gate=0;
            const auto m=ins.mnemonic;
            if (m==ZYDIS_MNEMONIC_RET) {
                if (checking || gate || !guarded || !saves || !consumed || pushed || reg[4].offset()!=0 ||
                    ins.operand_count_visible || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return {};
                return std::move(result);
            }
            const auto pc=ip;
            ip+=ins.length;
            if (m==ZYDIS_MNEMONIC_JMP || ins.meta.category==ZYDIS_CATEGORY_COND_BR) {
                if (!branch(ip,ins,v)) return {};
            } else if (checking || (gate && ip>gate) || !ordinary(pc,ins,v)) return {};
        }
        return {};
    }
};
} // namespace dfa::native::sysv_detail
