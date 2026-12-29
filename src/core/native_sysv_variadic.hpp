#pragma once
#include "native_entry_reads.hpp"
#include "native_function.hpp"
#include "native_memory_ssa.hpp"
#include "native_micro_ir.hpp"
#include <map>

namespace dfa::native::sysv_detail {
// A call-specific proof for the AMD64 register-save area. A conditional
// spill is not a consumer. Count a saved register only at a later,
// independently located load. AL is a bound, never an argument count.
// Every taken edge below depends solely on complete constants at this
// call site. A branch depending on an actual argument remains open.
class VariadicFrame {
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
    MemoryTrace frame;
    std::vector<Cell> cells;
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
        const auto hit=frame.reaching(static_cast<unsigned>(cells.size()),{*at,a.size},&remaining);
        if (hit.overlap!=AliasClass::MustAlias) return false;
        const auto &slot=cells[hit.position];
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
        frame.append(static_cast<unsigned>(cells.size()),{*at,bytes});
        cells.push_back({*at,x});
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
    using Route=FunctionCFG::Route;
    Route branch(const FlowInstruction &op,const Ins &ins) {
        if (gate || op.target==UINT32_MAX || !ins.raw.imm[0].is_relative) return Route::Reject;
        if (checking) {
            if (ins.mnemonic!=ZYDIS_MNEMONIC_JZ || op.target<=op.ip+op.length) return Route::Reject;
            gate=op.target;
            checking=false;
            guarded=true;
            return Route::Fall;
        }
        if (op.flow==Flow::Jump) return Route::Taken;
        if (!predicate || !((ins.opcode_map==ZYDIS_OPCODE_MAP_DEFAULT && (ins.opcode&0xf0)==0x70) ||
                            (ins.opcode_map==ZYDIS_OPCODE_MAP_0F && (ins.opcode&0xf0)==0x80))) return Route::Reject;
        const auto cc=unsigned(ins.opcode&15);
        if (!(cc>=2 && cc<=7) && cc<12) return Route::Reject;
        const auto [width,a,b]=*predicate;
        predicate.reset();
        const auto taken=fixed_width::Bound(cc,width,0,b,nullptr).apply(fixed_width::Facts::exact(a));
        return taken.is_bottom() ? Route::Fall : Route::Taken;
    }
    Route transfer(const FlowInstruction &op,const MicroOp &instr) {
        if (!instr || instr.ins->address_width!=64 || instr.ins->meta.branch_type==ZYDIS_BRANCH_TYPE_FAR ||
            (instr.ins->attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_BND|ZYDIS_ATTRIB_HAS_NOTRACK)) ||
            !image.loader_unchanged(op.ip,op.length)) return Route::Reject;
        if (gate && op.ip==gate) gate=0;
        if (op.flow==Flow::Jump || op.flow==Flow::Conditional) return branch(op,*instr.ins);
        if (instr.ins->mnemonic==ZYDIS_MNEMONIC_RET) {
            if (checking || gate || !guarded || !saves || !consumed || pushed || reg[4].offset()!=0 ||
                instr.ins->operand_count_visible || instr.ins->meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR)
                return Route::Reject;
            return Route::Done;
        }
        if (op.flow!=Flow::Next || checking || (gate && op.ip>gate)) return Route::Reject;
        auto ins=*instr.ins;
        const auto *v=instr.operands.data();
        ins.operand_count=U8(instr.operands.size());
        if (ins.operand_count_visible>ins.operand_count) return Route::Reject;
        Op normalized[ZYDIS_MAX_OPERAND_COUNT];
        if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY && ins.mnemonic!=ZYDIS_MNEMONIC_VZEROUPPER) {
            if ((ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_VEX && ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_EVEX) ||
                ins.operand_count_visible<2 || v[0].size>128 || ins.avx.vector_length!=128 ||
                (v[0].type!=ZYDIS_OPERAND_TYPE_MEMORY && (v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                    xmm_id(v[0].reg.value)<0))) return Route::Reject;
            if (ins.encoding==ZYDIS_INSTRUCTION_ENCODING_EVEX) {
                // Remove only a disabled EVEX mask, never a real predicate.
                if (ins.avx.mask.reg!=ZYDIS_REGISTER_K0 || ins.operand_count_visible<3 ||
                    v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || v[1].reg.value!=ZYDIS_REGISTER_K0) return Route::Reject;
                normalized[0]=v[0];
                std::copy(v+2,v+ins.operand_count,normalized+1);
                v=normalized;
                --ins.operand_count;
                --ins.operand_count_visible;
            }
        }
        return ordinary(op.ip,ins,v) ? Route::Fall : Route::Reject;
    }
public:
    VariadicFrame(const Image &image,const Slots &constants,unsigned &remaining,U8 al)
        :image(image),constants(constants),remaining(remaining),live(reader.initial()),al(al) {
        for (auto id:EntryReads::unix_regs)
            if (constants[id]) reg[id]=Value::number(*constants[id]);
        live[0]=live[10]=live[11]=255;
        reg[4]={Value::Stack,0};
    }

    std::optional<Result> inspect(U32 entry) {
        if (al>8 || !spend(4) || abi_at(image,entry).id!=AbiId::SysV64 ||
            (image.has_entry() && entry==image.pe.entry_rva)) return {};
        const auto range=image.function_range(entry);
        if (!range || range->first!=entry || remaining<3) return {};
        std::pmr::monotonic_buffer_resource storage;
        FunctionCode code(&storage);
        const bool ready=discover_local_body(image,entry,range->second,code,(remaining-1)/2,LocalBody::Direct);
        if (!spend(1+2*unsigned(code.ops.size())) || !ready) return {};
        const auto &cfg=function_cfg(image,code);
        if (!cfg.project(entry,remaining,[&](const auto &op) {
            return transfer(op,micro_op(image,code,op.ip,code.ops.at(op.ip)));
        })) return {};
        return std::move(result);
    }
};
} // namespace dfa::native::sysv_detail
