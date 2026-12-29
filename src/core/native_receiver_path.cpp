#include "native_dispatch_targets.hpp"
#include "native_decode.hpp"

// Local presentation only. A virtual-base adjustment needs two correlated
// operands. Carry their common input identity, rather than treating a word
// read before the vptr as an arbitrary address or a constant displacement.
namespace dfa::native::xref {
namespace {
using U32=std::uint32_t;
using I64=std::int64_t;
enum Kind { Unknown, Zero, Input, Table, Delta, Adjusted, Method };
struct Value {
    Kind kind=Unknown;
    int reg=-1;
    std::int32_t base=0,slot=0,method=0;
    bool operator==(const Value &) const = default;
};

struct Receiver {
    const Image &image;
    const TransferPaths &paths;
    U32 entry;
    unsigned fuel=320;
    bool abi=false,spill=false,nullable=false;

    static Value add(Value a,Value b) {
        if (a.kind==Delta) std::swap(a,b);
        if (a.kind!=Input || b.kind!=Delta || a.reg!=b.reg || a.base!=b.base) return {};
        b.kind=Adjusted;
        return b;
    }
    static Value offset(Value x,I64 displacement) {
        if (x.kind!=Input || displacement < -x.base || displacement>(1<<24)-x.base) return {};
        x.base+=static_cast<std::int32_t>(displacement);
        return x;
    }
    Value operand(U32 ip,const ZydisDecodedOperand &arg,unsigned depth) {
        if (arg.type!=ZYDIS_OPERAND_TYPE_REGISTER || arg.size!=64) return {};
        return before(ip,gpr_number(arg.reg.value),depth);
    }
    Value memory(U32 ip,const ZydisDecodedOperand &arg,unsigned depth,bool signed_word=false) {
        if (arg.type!=ZYDIS_OPERAND_TYPE_MEMORY || arg.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
            arg.size!=(signed_word ? 32 : 64) ||
            (arg.mem.segment!=ZYDIS_REGISTER_DS && arg.mem.segment!=ZYDIS_REGISTER_SS)) return {};
        const auto disp=arg.mem.disp.value;
        if (arg.mem.base==ZYDIS_REGISTER_RSP) {
            if (signed_word || arg.mem.index!=ZYDIS_REGISTER_NONE || disp<0 || disp>4096 || (disp&7)) return {};
            return before(ip,16+static_cast<int>(disp),depth);
        }
        auto value=before(ip,gpr_number(arg.mem.base),depth);
        if (arg.mem.index!=ZYDIS_REGISTER_NONE) {
            if (arg.mem.scale!=1 || disp || signed_word) return {};
            value=add(value,before(ip,gpr_number(arg.mem.index),depth));
        }
        if (value.kind==Table) {
            // Itanium: 64-bit offset from before the address point.
            // MSVC: sign-extended 32-bit vbtable entry after its header.
            if (!value.slot && (signed_word ? (disp>0 && disp<=4096 && !(disp&3)) :
                                              (disp<=-24 && disp>=-4096 && !(disp&7)))) {
                value.kind=Delta;
                value.slot=static_cast<std::int32_t>(disp);
                return value;
            }
            if (signed_word || disp<0 || disp>=32768 || (disp&7)) return {};
            value.kind=Method;
            value.method=static_cast<std::int32_t>(disp);
            return value;
        }
        if (signed_word) return {};
        if (value.kind==Input) value=offset(value,disp);
        else if (value.kind!=Adjusted || disp) return {};
        if (value.kind==Unknown || (value.base&7)) return {};
        value.kind=Table;
        return value;
    }

    Value conditional(U32 ip,int reg,const ZydisDecodedOperand &src,unsigned depth) {
        // Derived-to-base pointer conversions must preserve null. Accept
        // the adjusted arm only for a non-null instance of that same input.
        if (paths.root(ip)) return {};
        const auto length=paths.previous(ip);
        bool branch=false;
        if (!length || !paths.predecessors(ip,[&](auto){branch=true;}) || branch) return {};
        ZydisDecodedInstruction test;
        ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!intel_decoder().read(image.at(ip-length,true),test,args) || test.length!=length ||
            test.mnemonic!=ZYDIS_MNEMONIC_TEST || args[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            args[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || args[0].size!=64 || args[0].reg.value!=args[1].reg.value)
            return {};
        auto x=operand(ip-length,args[0],depth);
        if (x.kind!=Input || x.base) return {};
        const auto old=before(ip-length,reg,depth);
        if (old.kind!=Input || !old.base || old.reg!=x.reg) return {};
        auto null_arm=operand(ip-length,src,depth);
        if (null_arm!=x && null_arm.kind!=Zero) return {};
        nullable=true;
        return old;
    }

    Value through(U32 ip,int reg,unsigned depth) {
        if (!fuel) return {};
        --fuel;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand a[ZYDIS_MAX_OPERAND_COUNT];
        if (!intel_decoder().read_data(image.at(ip,true),ins,a)) return {};
        const auto group=ins.meta.category;
        if (group==ZYDIS_CATEGORY_CALL) {
            if (reg>=16) {
                if (!image.sysv_abi() && reg-16<32) return {};
                spill=true;
            } else if (!nonvolatile_gpr(static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+reg),image.sysv_abi())) return {};
            abi=true;
            return before(ip,reg,depth);
        }
        if (group==ZYDIS_CATEGORY_INTERRUPT || group==ZYDIS_CATEGORY_SYSCALL ||
            group==ZYDIS_CATEGORY_SYSRET || group==ZYDIS_CATEGORY_RET) return {};
        const auto m=ins.mnemonic;
        bool writes=false;
        for (unsigned j=0;j<ins.operand_count;++j) {
            const auto &x=a[j];
            if (!(x.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            if (x.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const auto id=gpr_number(x.reg.value);
                if (reg>=16 && id==4) return {};
                if (id==reg) {
                    if (j || x.size<32) return {};
                    writes=true;
                }
            } else if (reg>=16 && x.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                if (!frame_slot(x,ins.address_width) || x.mem.base!=ZYDIS_REGISTER_RSP || !x.size) return {};
                const auto where=x.mem.disp.value;
                if (where>=reg-16+8 || where+(x.size+7)/8<=reg-16) continue;
                if (j || where!=reg-16 || x.size!=64 || m!=ZYDIS_MNEMONIC_MOV) return {};
                return operand(ip,a[1],depth);
            }
        }
        if (!writes) return before(ip,reg,depth);
        if (ins.operand_count_visible!=2) return {};
        if (m==ZYDIS_MNEMONIC_XOR && a[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            a[0].reg.value==a[1].reg.value) return {Zero};
        if (a[0].size!=64) return {};
        if (m==ZYDIS_MNEMONIC_MOV && a[1].type==ZYDIS_OPERAND_TYPE_REGISTER) return operand(ip,a[1],depth);
        if (m==ZYDIS_MNEMONIC_ADD) {
            const auto x=before(ip,reg,depth);
            if (a[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) return offset(x,a[1].imm.value.s);
            return add(x,operand(ip,a[1],depth));
        }
        if (m==ZYDIS_MNEMONIC_CMOVZ) return conditional(ip,reg,a[1],depth);
        if (ins.address_width!=64 || a[1].type!=ZYDIS_OPERAND_TYPE_MEMORY) return {};
        if (m==ZYDIS_MNEMONIC_LEA) {
            const auto &mem=a[1].mem;
            const auto x=before(ip,gpr_number(mem.base),depth);
            if (mem.index==ZYDIS_REGISTER_NONE) return offset(x,mem.disp.value);
            if (mem.scale==1 && !mem.disp.value) return add(x,before(ip,gpr_number(mem.index),depth));
        }
        if (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVSXD)
            return memory(ip,a[1],depth,m==ZYDIS_MNEMONIC_MOVSXD);
        return {};
    }
    Value before(U32 ip,int reg,unsigned depth) {
        if (reg<0 || reg==4 || !fuel || depth>=64) return {};
        if (ip==entry) {
            bool loops=false;
            if (reg>=16 || !paths.predecessors(ip,[&](auto){loops=true;}) || loops) return {};
            return {Input,reg};
        }
        if (paths.root(ip)) return {};
        bool conflict=false,seen=false;
        Value common;
        auto visit=[&](U32 prev) {
            if (conflict) return;
            auto x=through(prev,reg,depth+1);
            if (x.kind==Unknown || (seen && common!=x)) conflict=true;
            common=x;
            seen=true;
        };
        if (const auto len=paths.previous(ip)) visit(ip-len);
        if (conflict || !paths.predecessors(ip,visit) || conflict || !seen) return {};
        return common;
    }
};
} // namespace

bool adjusted_receiver(const Image &image,const TransferPaths &paths,U32 entry,U32 site,
                       const ZydisDecodedOperand &src,DispatchInput &info,bool &abi) {
    Receiver trace{image,paths,entry};
    auto method=src.type==ZYDIS_OPERAND_TYPE_REGISTER ? trace.operand(site,src,0) : trace.memory(site,src,0);
    if (method.kind!=Method || (!method.slot && !trace.nullable) || method.reg<0) return false;
    info.receiver=method.reg;
    info.adjustment=method.base;
    info.slot=method.method;
    info.virtual_slot=method.slot;
    info.spill|=trace.spill;
    abi=trace.abi;
    return true;
}
} // namespace dfa::native::xref
