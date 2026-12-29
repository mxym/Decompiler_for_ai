#include "native_dispatch_targets.hpp"
#include "native_abi.hpp"
#include "native_xref_decode.hpp"

namespace dfa::native::xref {
namespace {
using U32=std::uint32_t;
using I64=std::int64_t;
enum Kind { Unknown, Repeated, Zero, Input, Table, Delta, Adjusted, Method };
struct Value {
    Kind kind=Unknown;
    int reg=-1;
    std::int32_t base=0,slot=0,method=0;
    bool operator==(const Value &) const = default;
};

// Walk a receiver back through intact register moves and exact spills.
// A field lookup carries its dereference suffix through joins. A virtual
// base adjustment requires two operands with the same input identity.
// Neither proof creates a control-flow edge.
struct Origins {
    struct Point {
        U32 ip;
        int reg; // 16+offset for a spill relative to the current RSP
        unsigned loads=0;
        std::int32_t member=0,slot=0;
        bool operator==(const Point &) const = default;
    };
    const Image &image;
    const TransferPaths &paths;
    U32 entry,end=0; // field lookups require a bounded PE function
    unsigned fuel=end ? 384u : 320u;
    bool abi=false,spill=false,nullable=false;
    std::vector<Point> visited{};
    TransferDecode::Data scratch{};
    const TransferDecode::Data *read(U32 ip) {
        const auto bytes=image.at(ip,true);
        if (paths.decoded) return paths.decoded->read(ip,bytes,scratch);
        return intel_decoder().read_data(bytes,scratch.ins,scratch.ops) ? &scratch : nullptr;
    }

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
    Value operand(Point point,const ZydisDecodedOperand &arg,unsigned depth) {
        if (arg.type!=ZYDIS_OPERAND_TYPE_REGISTER || arg.size!=64) return {};
        point.reg=gpr_number(arg.reg.value);
        return before(point,depth);
    }
    Value memory(Point point,const ZydisDecodedOperand &arg,unsigned depth,bool signed_word=false) {
        if (arg.type!=ZYDIS_OPERAND_TYPE_MEMORY || arg.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
            arg.size!=(signed_word ? 32 : 64) ||
            (arg.mem.segment!=ZYDIS_REGISTER_DS && arg.mem.segment!=ZYDIS_REGISTER_SS)) return {};
        const auto disp=arg.mem.disp.value;
        if (arg.mem.base==ZYDIS_REGISTER_RSP || end) {
            if (signed_word || arg.mem.index!=ZYDIS_REGISTER_NONE || disp<0 ||
                disp>(end ? 1<<20 : 4096) || (disp&7)) return {};
            point.reg=gpr_number(arg.mem.base);
            if (point.reg==4) point.reg=16+int(disp);
            else switch (point.loads++) {
            case 0: if (disp>=32768) return {}; point.slot=int(disp); break;
            case 1: if (disp) return {}; break;
            case 2: point.member=int(disp); break;
            default: return {};
            }
            return before(point,depth);
        }
        const auto ip=point.ip;
        auto value=before({ip,gpr_number(arg.mem.base)},depth);
        if (arg.mem.index!=ZYDIS_REGISTER_NONE) {
            if (arg.mem.scale!=1 || disp || signed_word) return {};
            value=add(value,before({ip,gpr_number(arg.mem.index)},depth));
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
        ZydisDecodedInstruction test;
        ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        TransferTargets path;
        bool taken=false;
        if (!paths.incoming(image,ip,taken,test,args,path) || taken ||
            test.mnemonic!=ZYDIS_MNEMONIC_TEST || args[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            args[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || args[0].size!=64 || args[0].reg.value!=args[1].reg.value)
            return {};
        auto x=operand({ip,0},args[0],depth);
        if (x.kind!=Input || x.base) return {};
        const auto old=before({ip,reg},depth);
        if (old.kind!=Input || !old.base || old.reg!=x.reg) return {};
        auto null_arm=operand({ip,0},src,depth);
        if (null_arm!=x && null_arm.kind!=Zero) return {};
        nullable=true;
        return old;
    }

    Value through(Point point,unsigned depth) {
        const auto ip=point.ip;
        const int reg=point.reg;
        if (!fuel || (end && (ip<entry || ip>=end))) return {};
        --fuel;
        const auto *row=read(ip);
        if (!row || (end && row->ins.length>end-ip)) return {};
        const auto &ins=row->ins;
        const auto *a=row->ops;
        const auto group=ins.meta.category;
        if (group==ZYDIS_CATEGORY_CALL) {
            const auto &convention=image.sysv_abi() ? sysv64_abi : win64_abi;
            if (reg>=16) {
                if (unsigned(reg-16)<convention.shadow) return {};
                if (image.sysv_abi()) spill=true;
                else if (!paths.follow_saved_slot(image,ip,ins,unsigned(reg-16),fuel,spill)) return {};
            } else if (!(convention.preserved_gpr()&(1u<<reg))) return {};
            abi=true;
            return before(point,depth);
        }
        if (group==ZYDIS_CATEGORY_INTERRUPT || group==ZYDIS_CATEGORY_SYSCALL ||
            group==ZYDIS_CATEGORY_SYSTEM || terminal_instruction(ins,image.pe.subsystem)) return {};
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
                return operand(point,a[1],depth);
            }
        }
        if (!writes) return before(point,depth);
        if (ins.operand_count_visible!=2 || (end && m!=ZYDIS_MNEMONIC_MOV)) return {};
        if (m==ZYDIS_MNEMONIC_XOR && a[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            a[0].reg.value==a[1].reg.value) return {Zero};
        if (a[0].size!=64) return {};
        // A second operand may outlive the next read into scratch.
        const auto src=a[1];
        if (m==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_REGISTER) return operand(point,src,depth);
        if (m==ZYDIS_MNEMONIC_ADD) {
            const auto x=before(point,depth);
            if (src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) return offset(x,src.imm.value.s);
            return add(x,operand(point,src,depth));
        }
        if (m==ZYDIS_MNEMONIC_CMOVZ) return conditional(ip,reg,src,depth);
        if (ins.address_width!=64 || src.type!=ZYDIS_OPERAND_TYPE_MEMORY) return {};
        if (m==ZYDIS_MNEMONIC_LEA) {
            const auto &mem=src.mem;
            const auto x=before({ip,gpr_number(mem.base)},depth);
            if (mem.index==ZYDIS_REGISTER_NONE) return offset(x,mem.disp.value);
            if (mem.scale==1 && !mem.disp.value) return add(x,before({ip,gpr_number(mem.index)},depth));
        }
        if (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVSXD)
            return memory(point,src,depth,m==ZYDIS_MNEMONIC_MOVSXD);
        return {};
    }

    Value before(Point point,unsigned depth) {
        const auto [ip,reg,loads,member,slot]=point;
        if (reg<0 || reg==4) return {};
        if (end) {
            // Every incoming edge has already paid its cost. A repeated
            // obligation needs no new proof and supplies no evidence.
            if (std::find(visited.begin(),visited.end(),point)!=visited.end()) return {Repeated};
            visited.push_back(point);
            if (paths.root(ip)) {
                if (ip!=entry || loads!=3 || reg>=16) return {};
                const auto position=win64_abi.ordinal(reg);
                return position<0 ? Value{} : Value{Method,position,member,0,slot};
            }
        } else {
            if (!fuel || depth>=64) return {};
            if (ip==entry) {
                bool loops=false;
                if (reg>=16 || !paths.predecessors(ip,[&](auto){loops=true;}) || loops) return {};
                return {Input,reg};
            }
            if (paths.root(ip)) return {};
        }
        bool conflict=false,seen=false;
        Value common{Repeated};
        auto visit=[&](U32 prev) {
            if (conflict) return;
            seen=true;
            point.ip=prev;
            const auto x=through(point,depth+1);
            if (x.kind==Repeated) return;
            if (x.kind==Unknown || (common.kind!=Repeated && common!=x)) conflict=true;
            common=x;
        };
        if (const auto len=paths.previous(ip)) visit(ip-len);
        if (conflict || !paths.predecessors(ip,visit) || conflict || !seen) return {};
        return common;
    }
};
} // namespace

std::optional<FieldSource> field_source(const Image &image,FunctionRegions::Span fn,
        U32 site,const TransferPaths &paths,bool &abi) {
    if (site<fn.first || site>=fn.second || image.sysv_abi()) return {};
    Origins trace{image,paths,fn.first,fn.second};
    const auto *row=trace.read(site);
    if (!row || row->ins.operand_count_visible!=1 || row->ins.length>fn.second-site ||
        (row->ins.mnemonic!=ZYDIS_MNEMONIC_JMP && row->ins.mnemonic!=ZYDIS_MNEMONIC_CALL)) return {};
    const auto &src=row->ops[0];
    const auto x=indexed_pointer(row->ins,src) ? trace.memory({site,0},src,0) : trace.operand({site,0},src,0);
    if (x.kind!=Method) return {};
    abi|=trace.abi;
    return FieldSource{U32(x.reg),U32(x.base),U32(x.method),trace.spill};
}

bool adjusted_receiver(const Image &image,const TransferPaths &paths,U32 entry,U32 site,
                       const ZydisDecodedOperand &src,DispatchInput &info,bool &abi) {
    Origins trace{image,paths,entry};
    auto method=src.type==ZYDIS_OPERAND_TYPE_REGISTER ? trace.operand({site,0},src,0) : trace.memory({site,0},src,0);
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
