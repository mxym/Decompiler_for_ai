#include "native_exception.hpp"
#include "native_elf.hpp"
#include "native_function_cfg.hpp"
#include "native_dominance.hpp"
#include "native_transfer_frontier.hpp"
#include "native_decode.hpp"
#include "native_function.hpp"
#include "native_pe_runtime.hpp"
#include "native_noreturn.hpp"
#include "native_pdata.hpp"
#include "native_unwind.hpp"
#include <bit>
#include <cstring>
#include <memory>
#include <unordered_set>

namespace dfa::native {
std::uint32_t exception_key(const Image &image,const Image::RuntimePiece &piece) {
    if (image.is_elf()) {
        if (const auto f=elf_eh_frame(image,piece.entry,piece.entry_end)) return f->lsda;
        return 0;
    }
    return piece.handler && !image.at(piece.handler,true).empty() ? piece.handler : 0;
}

// A directory page holds cheap layout tests, not decoded handlers.
// A cache collision replaces the entire immutable page. The same row
// order and budget of eight candidate walks per shape apply on every hit.
struct Image::UnwindPeers {
    static constexpr std::size_t rows=512;
    enum Shape : std::uint8_t { Gnu=1, Seh=2, Fh4=4, SingleScope=8, UnwindOnly=16 };
    struct Page {
        std::size_t first;
        std::array<std::uint32_t,rows> handlers{};
        std::array<std::uint8_t,rows> shapes{};
    };
    std::array<std::shared_ptr<const Page>,16> pages;
    std::mutex mutex;
    std::shared_ptr<const Page> get(const Image &image,const RuntimeTable &table,std::size_t first) {
        auto &slot=pages[(first/rows)%pages.size()];
        {
            std::lock_guard guard(mutex);
            if (slot && slot->first==first) return slot;
        }
        auto page=std::make_shared<Page>();
        page->first=first;
        const auto end=std::min(first+rows,table.count());
        for (auto i=first;i<end;++i) {
            const auto peer=table.metadata_at(i).handler;
            if (!peer) continue;
            const auto header=image.at(peer->handler_data);
            if (header.size()<4) continue;
            const auto offset=i-first;
            page->handlers[offset]=peer->handler;
            auto &shape=page->shapes[offset];
            if (header[0]==0xff && header[1]!=0xff) shape|=Gnu;
            std::uint32_t info=0;
            std::memcpy(&info,header.data(),4);
            // A private scope table needs multiple records or an
            // actual filter to be an independent witness.
            if (info>1 && info<=8192) shape|=Seh;
            else if (info==1 && header.size()>=20) {
                std::uint32_t filter=0,jump=0;
                std::memcpy(&filter,header.data()+12,4);
                std::memcpy(&jump,header.data()+16,4);
                shape|=filter>1 && jump ? Seh : SingleScope;
            }
            // A private FH4 witness must have a try block and its own
            // IP map. A cleanup or a catch funclet alone cannot prove it.
            if (info && peer->handler_flags) {
                const auto raw=image.at(info);
                if (raw.size()<4) continue;
                if ((peer->handler_flags&1) && (raw[0]&0x93)==0x10) shape|=Fh4;
                if ((peer->handler_flags&2) && (raw[0]&0x9b)==8) shape|=UnwindOnly;
            }
        }
        std::lock_guard guard(mutex);
        slot=page;
        return page;
    }
};

enum class ExceptionRootScan::Language : std::uint8_t { Unknown, Other, Gnu, GnuC, Fh3, Fh4, Seh, GsSeh };
namespace {
using Language=ExceptionRootScan::Language;
using Personality=ExceptionRootScan::Personality;
struct InvalidMetadata {};
void require(bool ok) { if (!ok) throw InvalidMetadata{}; }
struct Reader {
    std::span<const std::uint8_t> bytes;
    std::uint32_t pos;
    std::uint32_t word(unsigned n=4) {
        require(n<=4 && bytes.size()>=n);
        std::uint32_t v=0;
        for (unsigned i=0;i<n;++i) v|=std::uint32_t(bytes[i])<<(8*i);
        bytes=bytes.subspan(n);
        pos+=n;
        return v;
    }
    std::uint32_t compressed() {
        const auto first=word(1);
        const auto extra=std::countr_one(first & 15u);
        if (extra==4) return word();
        return ((word(extra)<<8)|first)>>(extra+1);
    }
    std::int64_t leb(bool signed_value=false) {
        std::int64_t v=0;
        for (unsigned shift=0;shift<35;shift+=7) {
            const auto b=word(1);
            v|=std::int64_t(b&127)<<shift;
            if (!(b&128)) {
                if (signed_value && (b&64)) v-=INT64_C(1)<<(shift+7);
                require(v>=INT32_MIN && v<=(signed_value ? INT64_C(2147483647) : INT64_C(4294967295)));
                return v;
            }
        }
        throw InvalidMetadata{};
    }
    unsigned uleb() { return static_cast<unsigned>(leb()); }
};
Reader data(const Image &im,std::uint32_t rva) {
    require(rva && im.readonly_section(rva,1));
    return {im.at(rva),rva};
}
std::uint32_t sum(std::uint32_t a,std::uint32_t b) {
    require(b<=UINT32_MAX-a);
    return a+b;
}
std::string at(std::uint32_t rva) { return "+0x"+hex_rva(rva); }
struct Budget {
    unsigned left=8192;
    unsigned take(unsigned n) { require(n<=left); left-=n; return n; }
};
Language language(std::string_view name) {
    if (name=="__C_specific_handler") return Language::Seh;
    if (name=="__GSHandlerCheck_SEH") return Language::GsSeh;
    if (name=="__gxx_personality_seh0") return Language::Gnu;
    if (name=="__gcc_personality_seh0") return Language::GnuC;
    if (name=="__CxxFrameHandler4" || name=="__GSHandlerCheck_EH4") return Language::Fh4;
    if (name=="__CxxFrameHandler3" || name=="__GSHandlerCheck_EH") return Language::Fh3;
    return name.empty() ? Language::Unknown : Language::Other;
}
// A Win64 language wrapper can check the data after a FuncInfo RVA
// or a variable-length scope table. Require all four forwarded inputs
// and the gate through the same dispatcher record.
Personality delegated_handler(const Image &im,std::uint32_t entry) {
    constexpr auto unknown=Language::Unknown;
    const auto row=im.runtime_piece(entry);
    if (!row || row->begin!=entry || row->entry!=entry || row->handler_data ||
        row->end-entry>256 || !im.contiguous_code(entry,row->end-entry)) return unknown;
    enum Source { None, Record, Frame, Context, Dispatcher, HandlerData, Trailer, Stack,
                  Mask, MaskOne, MaskTwo, MaskEither, One, Two, ZeroOrMinusOne, ZeroOrOne, OneOrTwo,
                  RecordFlags, UnwindFlags, ScopeCount, ScopeBytes, ScopeEnd, ScopeTrailer };
    const auto flag=[](Source s){return s==One ? 1 : s==Two ? 2 : s==OneOrTwo ? 3 : 0;};
    const auto masked=[](Source s){return s==MaskOne ? 1 : s==MaskTwo ? 2 : s==MaskEither ? 3 : 0;};
    const auto selection=[](int bits){return bits==1 ? MaskOne : bits==2 ? MaskTwo : bits==3 ? MaskEither : None;};
    std::array<Source,16> regs{};
    const auto id=[](ZydisRegister r) {
        const auto root=ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r);
        return root>=ZYDIS_REGISTER_RAX && root<=ZYDIS_REGISTER_R15 ? int(ZydisRegisterGetId(root)) : -1;
    };
    auto &rcx=regs[id(ZYDIS_REGISTER_RCX)], &rdx=regs[id(ZYDIS_REGISTER_RDX)];
    auto &r8=regs[id(ZYDIS_REGISTER_R8)], &r9=regs[id(ZYDIS_REGISTER_R9)];
    rcx=Record; rdx=Frame; r8=Context; r9=Dispatcher;
    regs[id(ZYDIS_REGISTER_RSP)]=Stack;
    bool checked=false,scopes=false;
    enum { NoFlags, ZeroOnDispatch, CarryOnUnwind } flags=NoFlags;
    std::uint8_t tested=0;
    std::uint32_t skip=0;
    for (auto pc=entry;pc<row->end;) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE]{};
        if (!intel_decoder().read(im.at(pc,true),ins,ops) || ins.length>row->end-pc) return unknown;
        pc+=ins.length;
        const auto &a=ops[0],&b=ops[1];
        const auto source=[&](const ZydisDecodedOperand &v) {
            if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && id(v.reg.value)>=0) {
                const auto s=regs[id(v.reg.value)];
                if (v.size==64 || (v.size==32 && (s==Mask || flag(s) || masked(s)))) return s;
            }
            if (v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && a.size==32)
                return v.imm.value.u==1 ? One : v.imm.value.u==2 ? Two : None;
            if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && ins.address_width==64 && id(v.mem.base)>=0 &&
                v.mem.index==ZYDIS_REGISTER_NONE &&
                (v.mem.segment==ZYDIS_REGISTER_DS || v.mem.segment==ZYDIS_REGISTER_SS)) {
                const auto base=regs[id(v.mem.base)];
                if (base==Dispatcher && v.mem.disp.value==0x38 && v.size==64) return HandlerData;
                if (base==Record && v.mem.disp.value==4 && v.size==32) return RecordFlags;
                if (base==HandlerData && !v.mem.disp.value && v.size==32 &&
                    ins.mnemonic==ZYDIS_MNEMONIC_MOV) return ScopeCount;
                if ((base==HandlerData || base==ScopeEnd) && v.mem.disp.value==4) {
                    if (ins.mnemonic==ZYDIS_MNEMONIC_LEA) return base==ScopeEnd ? ScopeTrailer : Trailer;
                    if (checked && v.size==32 && scopes==(base==ScopeEnd)) return Mask;
                }
            }
            return None;
        };
        const auto m=ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_CALL && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR) {
            const auto dest=std::int64_t(pc)+ins.raw.imm[0].value.s;
            if (ins.raw.imm[0].is_relative && (dest<0 || dest>=im.pe.image_size ||
                (dest>=entry && dest<row->end) || im.at(static_cast<std::uint32_t>(dest),true).empty())) return unknown;
            if (!checked) {
                if (!ins.raw.imm[0].is_relative || rcx!=Frame || rdx!=Dispatcher ||
                    (r8!=Trailer && r8!=ScopeTrailer)) return unknown;
                scopes=r8==ScopeTrailer;
                checked=true;
                for (std::uint8_t i=0;i<regs.size();++i)
                    if (!win64_nonvolatile_gpr(ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,i))) regs[i]=None;
                continue;
            }
            if (skip<pc || rcx!=Record || rdx!=Frame || r8!=Context || r9!=Dispatcher) return unknown;
            const auto full=ins.raw.imm[0].is_relative ? import_thunk_name(im,static_cast<std::uint32_t>(dest)) :
                                                        import_target(im,pc-ins.length,ins,a);
            if (skip!=pc) {
                ZydisDecodedInstruction save;
                if (!intel_decoder().read(im.at(pc,true),save,ops) || pc+save.length!=skip ||
                    save.mnemonic!=ZYDIS_MNEMONIC_MOV || a.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                    b.type!=ZYDIS_OPERAND_TYPE_REGISTER || b.reg.value!=ZYDIS_REGISTER_EAX) return unknown;
            }
            const auto bang=full.find('!');
            if (bang==full.npos) {
                // A local delegate is evidence for the per-owner gate
                // only. The target still needs an independent witness.
                if (ins.raw.imm[0].is_relative && tested && im.loader_unchanged(pc-ins.length,ins.length))
                    return {unknown,tested,scopes,static_cast<std::uint32_t>(dest)};
                return unknown;
            }
            auto dll=full.substr(0,bang);
            for (char &c:dll) if (c>='A' && c<='Z') c=char(c+'a'-'A');
            const auto name=std::string_view(full).substr(bang+1);
            if (scopes && name=="__C_specific_handler" && (dll=="ntdll.dll" || dll=="msvcrt.dll" ||
                dll=="vcruntime140.dll" || dll=="vcruntime140d.dll")) return {Language::GsSeh,tested,true};
            if (scopes || (dll!="msvcrt.dll" && dll!="vcruntime140.dll" && dll!="vcruntime140d.dll" &&
                dll!="vcruntime140_1.dll" && dll!="vcruntime140_1d.dll")) return unknown;
            if (name=="__CxxFrameHandler3") return {Language::Fh3,tested};
            if (name=="__CxxFrameHandler4") return {Language::Fh4,tested};
            return unknown;
        }
        if (m==ZYDIS_MNEMONIC_JZ && tested && !skip && ins.raw.imm[0].is_relative) {
            const auto dest=std::int64_t(pc)+ins.raw.imm[0].value.s;
            if (dest<=pc || dest>=row->end) return unknown;
            skip=static_cast<std::uint32_t>(dest);
            continue;
        }
        if (tested && !skip) return unknown;
        if (m==ZYDIS_MNEMONIC_TEST && checked && !skip && a.size==32) {
            if (source(a)==Mask) tested=static_cast<std::uint8_t>(flag(source(b)));
            else if (a.type==ZYDIS_OPERAND_TYPE_REGISTER && b.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                     a.reg.value==b.reg.value) tested=static_cast<std::uint8_t>(masked(source(a)));
            if (!tested) return unknown;
            continue;
        }
        if (!checked && (m==ZYDIS_MNEMONIC_PUSH || m==ZYDIS_MNEMONIC_NOP ||
                         m==ZYDIS_MNEMONIC_ENDBR64)) continue;
        if (m==ZYDIS_MNEMONIC_MOV && a.type==ZYDIS_OPERAND_TYPE_MEMORY && !checked &&
            id(a.mem.base)>=0 && regs[id(a.mem.base)]==Stack && a.mem.index==ZYDIS_REGISTER_NONE &&
            a.mem.disp.value>=8 && a.mem.disp.value<=32 && a.size==64 &&
            b.type==ZYDIS_OPERAND_TYPE_REGISTER && win64_nonvolatile_gpr(b.reg.value)) continue;
        if (a.type!=ZYDIS_OPERAND_TYPE_REGISTER || id(a.reg.value)<0) return unknown;
        auto &dst=regs[id(a.reg.value)];
        if (m==ZYDIS_MNEMONIC_MOV) dst=source(b);
        else if (m==ZYDIS_MNEMONIC_LEA && a.size==64 && (source(b)==Trailer || source(b)==ScopeTrailer))
            dst=source(b);
        else if (!checked && m==ZYDIS_MNEMONIC_SHL && a.size==64 && dst==ScopeCount &&
            b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && b.imm.value.u==4) dst=ScopeBytes;
        else if (!checked && m==ZYDIS_MNEMONIC_ADD && a.size==64 && dst==ScopeBytes &&
            source(b)==HandlerData) dst=ScopeEnd;
        else if (m==ZYDIS_MNEMONIC_SUB && !checked && a.reg.value==ZYDIS_REGISTER_RSP &&
                 b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) dst=None;
        else if (checked && !skip && (m==ZYDIS_MNEMONIC_NEG || m==ZYDIS_MNEMONIC_SBB ||
                 m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_CMOVZ)) {
            // Some wrappers select bit 1 or 2 with SBB / NEG / ADD.
            // Others mask the data first and use CMOV to select a result.
            const auto before=flags;
            if (m!=ZYDIS_MNEMONIC_CMOVZ) flags=NoFlags;
            const bool low=a.size==8 && (a.reg.value<ZYDIS_REGISTER_AH || a.reg.value>ZYDIS_REGISTER_BH);
            if (low && dst==RecordFlags && m==ZYDIS_MNEMONIC_AND && b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                b.imm.value.u==0x66) { dst=UnwindFlags; flags=ZeroOnDispatch; }
            else if (low && dst==UnwindFlags && m==ZYDIS_MNEMONIC_NEG) { dst=None; flags=CarryOnUnwind; }
            else if (a.size!=32) dst=None;
            else if (m==ZYDIS_MNEMONIC_SBB && before==CarryOnUnwind && b.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                     b.reg.value==a.reg.value) dst=ZeroOrMinusOne;
            else if (m==ZYDIS_MNEMONIC_NEG && dst==ZeroOrMinusOne) dst=ZeroOrOne;
            else if (m==ZYDIS_MNEMONIC_ADD && dst==ZeroOrOne && source(b)==One) dst=OneOrTwo;
            else if (m==ZYDIS_MNEMONIC_AND && dst==Mask) dst=selection(flag(source(b)));
            else if (m==ZYDIS_MNEMONIC_CMOVZ && before==ZeroOnDispatch && dst==MaskTwo && source(b)==MaskOne)
                dst=MaskEither;
            else dst=None;
        } else return unknown;
    }
    return unknown;
}

Personality personality(const Image &im,std::uint32_t ip) {
    const auto &decoder=intel_decoder();
    for (unsigned i=0;i<4;++i) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!decoder.read(im.at(ip,true),ins,ops)) break;
        if (ins.mnemonic==ZYDIS_MNEMONIC_ENDBR64) { ip+=ins.length; continue; }
        if (ins.mnemonic!=ZYDIS_MNEMONIC_JMP) break;
        if (ins.raw.imm[0].is_relative) {
            const auto target=std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s;
            if (target<0 || target>=im.pe.image_size) break;
            ip=static_cast<std::uint32_t>(target);
            continue;
        }
        const auto full=import_target(im,ip,ins,ops[0]);
        const auto bang=full.find('!');
        if (bang!=full.npos) return language(std::string_view(full).substr(bang+1));
        break;
    }
    auto named=language(im.export_label(ip));
    if (named==Language::Unknown && im.coff) named=language(im.coff_label(ip,96));
    return named==Language::Unknown ? delegated_handler(im,ip) : named;
}

// Only the wrapper code is shared. Its conditional call may be suppressed
// by this particular .xdata record, even for identical handler addresses.
Language owner_language(const Image &im,const Image::RuntimePiece &fn,Personality p) {
    if (!p.gate) return p.language;
    const auto header=im.at(fn.handler_data);
    if (header.size()<8) return Language::Other;
    unsigned offset=4;
    if (p.scopes) {
        const auto count=Reader{header,fn.handler_data}.word();
        if (!count || count>8192) return Language::Other;
        offset+=16*count;
    }
    if (header.size()<offset+4 || !im.readonly_section(fn.handler_data,offset+4) ||
        !(header[offset]&p.gate&fn.handler_flags)) return Language::Other;
    return p.language;
}
std::string type_name(const Image &im,std::uint32_t type) {
    if (!type) return "(...)";
    // The descriptor is display metadata, not an edge. Other producers
    // (including Rust on MSVC) use ordinary identifiers instead of MSVC
    // RTTI. A missing or malformed name must not drop sibling clauses.
    const auto unknown=[&] { return "type "+at(type); };
    const auto bytes=im.at(type);
    if (bytes.size()<=17) return unknown();
    const auto max=std::min<std::size_t>(bytes.size()-16,256);
    const auto *name=reinterpret_cast<const char *>(bytes.data()+16);
    const auto *end=static_cast<const char *>(std::memchr(name,0,max));
    if (!end || end==name) return unknown();
    const std::string_view s(name,static_cast<std::size_t>(end-name));
    if (s.front()!='.') {
        // Do not let untrusted strings inject extra clauses, controls
        // or a catch-all spelling into the textual record.
        if (s.size()<=96 && std::all_of(s.begin(),s.end(),[](char c) {
            return (c>='a' && c<='z') || (c>='A' && c<='Z') || (c>='0' && c<='9') ||
                   c=='_' || c==':' || c=='$' || c=='@' || c=='.';
        })) return std::string(s);
        return unknown();
    }
    if (s==".D") return "char";
    if (s==".C") return "signed char";
    if (s==".E") return "unsigned char";
    if (s==".F") return "short";
    if (s==".G") return "unsigned short";
    if (s==".H") return "int";
    if (s==".I") return "unsigned int";
    if (s==".J") return "long";
    if (s==".K") return "unsigned long";
    if (s==".M") return "float";
    if (s==".N") return "double";
    if (s=="._J") return "long long";
    if (s=="._K") return "unsigned long long";
    if (s=="._N") return "bool";
    if (auto cls=msvc_class_name(s);!cls.empty()) return cls;
    return unknown();
}
void target(const Image &im,std::uint32_t ip) {
    const auto code=im.at(ip,true);
    ZydisDecodedInstruction ins;
    require(ip && !code.empty() && intel_decoder().read(code,ins,nullptr));
}
void catch_target(const Image &im,std::uint32_t ip) {
    target(im,ip);
    if (auto fn=im.function_range(ip)) require(fn->first==ip);
}
std::string states(unsigned lo,unsigned hi) {
    return "try state "+std::to_string(lo)+(lo==hi ? "" : ".."+std::to_string(hi));
}
std::string interval(std::uint32_t lo,std::uint32_t hi) {
    return "["+at(lo)+", "+at(hi)+")";
}

// State changes apply until the next entry. These are runtime PC ranges,
// not lexical try boundaries: synchronous exceptions can have sparse maps.
struct StateMap {
    struct Change { std::uint32_t pc,encoded; }; // state + 1, zero outside a try
    std::vector<Change> changes;
    using Span=std::pair<std::uint32_t,std::uint32_t>;
    struct Slice { unsigned first=0,last=0; };
    std::vector<unsigned> ranks;
    std::vector<Span> spans;
    std::vector<Slice> nodes;
    unsigned work=131072; // Charge every input span copied into a path.

    // Each protected set is an interval, either in raw state order
    // (try) or in preorder of the unwind tree (cleanup). Sort once per
    // order. A large fan-out additionally stores the merged PC runs of
    // canonical subintervals, so a long unwind chain needn't enumerate
    // all its descendants afresh for every cleanup.
    template<class Rank>
    void prepare(std::uint32_t end,Rank rank) {
        struct Run { unsigned state; Span pcs; };
        std::vector<Run> ordered;
        ordered.reserve(changes.size());
        for (std::size_t i=0;i<changes.size();++i) {
            const auto [pc,encoded]=changes[i];
            const auto next=i+1<changes.size() ? changes[i+1].pc : end;
            if (!encoded || pc>=next) continue;
            const auto key=rank(encoded-1);
            if (key==UINT32_MAX) continue;
            if (!ordered.empty() && ordered.back().state==key && ordered.back().pcs.second==pc)
                ordered.back().pcs.second=next;
            else ordered.push_back({key,{pc,next}});
        }
        if (!std::ranges::is_sorted(ordered,{},&Run::state)) {
            std::sort(ordered.begin(),ordered.end(),[](const auto &a,const auto &b) {
                return a.state!=b.state ? a.state<b.state : a.pcs.first<b.pcs.first;
            });
        }
        ranks.clear();
        spans.clear();
        nodes.clear();
        ranks.reserve(ordered.size());
        spans.reserve(ordered.size());
        for (const auto &r:ordered) {
            ranks.push_back(r.state);
            spans.push_back(r.pcs);
        }
    }
    // A nested FH4 continuation needs a state witness before the try
    // records have all been read. Reuse that same order for PC queries.
    void state_order(std::uint32_t end) {
        if (ranks.empty()) prepare(end,[](unsigned state){ return state; });
    }
    void index(std::size_t paths) {
        if (paths*ranks.size()<=32768) return;
        const auto count=static_cast<unsigned>(ranks.size());
        const auto base=std::bit_ceil(count);
        nodes.resize(2*base);
        for (unsigned i=0;i<count;++i) nodes[base+i]={i,i+1};
        for (auto k=base-1;k;--k) {
            auto a=nodes[2*k],b=nodes[2*k+1];
            if (b.first==b.last) { nodes[k]=a; continue; }
            const auto first=static_cast<unsigned>(spans.size());
            while (a.first<a.last || b.first<b.last) {
                const auto next=b.first==b.last || (a.first<a.last && spans[a.first]<spans[b.first])
                    ? spans[a.first++] : spans[b.first++];
                if (spans.size()>first && spans.back().second==next.first) spans.back().second=next.second;
                else spans.push_back(next);
            }
            nodes[k]={first,static_cast<unsigned>(spans.size())};
        }
    }
    bool collect(unsigned lo,unsigned hi,std::vector<Span> &out) {
        const auto bound=[&](unsigned x) {
            return static_cast<unsigned>(std::lower_bound(ranks.begin(),ranks.end(),x)-ranks.begin());
        };
        auto first=bound(lo),last=bound(hi);
        if (first==last) return true;
        auto append=[&](Slice s) {
            if (s.last-s.first>work) return false;
            work-=s.last-s.first;
            out.insert(out.end(),spans.begin()+s.first,spans.begin()+s.last);
            return true;
        };
        if (nodes.empty()) {
            if (!append({first,last})) return false;
        } else {
            const auto base=static_cast<unsigned>(nodes.size()/2);
            for (first+=base,last+=base;first<last;first/=2,last/=2) {
                if ((first&1) && !append(nodes[first++])) return false;
                if ((last&1) && !append(nodes[--last])) return false;
            }
        }
        if (out.size()<=1) return true;
        std::ranges::sort(out);
        std::size_t size=0;
        for (const auto &r:out) {
            if (size && out[size-1].second==r.first) out[size-1].second=r.second;
            else out[size++]=r;
        }
        out.resize(size);
        return true;
    }
    void describe(ExceptionPaths::Path &path,unsigned lo,unsigned hi) {
        if (!collect(lo,hi,path.ranges)) {
            path.ranges.clear();
            path.pc_incomplete=true;
            path.detail+="; state PC scan budget exhausted";
            return;
        }
        if (path.ranges.empty()) return;
        path.detail+="; state PCs ";
        for (std::size_t i=0;i<path.ranges.size();++i) {
            if (i==4) { path.detail+=", ... ("+std::to_string(path.ranges.size())+" ranges)"; break; }
            if (i) path.detail+=", ";
            path.detail+=interval(path.ranges[i].first,path.ranges[i].second);
        }
        if (path.ranges.size()==1) {
            path.begin=path.ranges.front().first;
            path.end=path.ranges.front().second;
            path.ranges.clear();
        }
    }
};

// Both editions describe protected try states [lo,hi] and the states
// belonging to their catches (hi,last]. In FH3 a try *inside* a catch can
// share the same state map. On rethrow, its enclosing catch's own sibling
// clauses are no longer candidates.
struct TryBlock {
    unsigned lo,hi,last;
    std::size_t first,count;
    unsigned outer=0;
};

// MSVC's throw helper also raises new exceptions. Require the compiler's
// pair of whole-register null arguments immediately before the transfer.
unsigned null_argument(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
    if (ins.operand_count_visible!=2 || ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return 0;
    if (ins.mnemonic==ZYDIS_MNEMONIC_MOV) {
        if (ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || ops[1].imm.value.u) return 0;
    } else if ((ins.mnemonic!=ZYDIS_MNEMONIC_XOR && ins.mnemonic!=ZYDIS_MNEMONIC_SUB) ||
               ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || ops[1].reg.value!=ops[0].reg.value) return 0;
    switch (ops[0].reg.value) {
    case ZYDIS_REGISTER_RCX: case ZYDIS_REGISTER_ECX: return 1;
    case ZYDIS_REGISTER_RDX: case ZYDIS_REGISTER_EDX: return 2;
    default: return 0;
    }
}

// FH3 and FH4 catches without continuation slots can return a PC in
// RAX. A direct branch can select a shared epilogue. Any other operation
// besides padding or the recognized stack restores ends that proof.
bool restores_stack(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
    if (ins.mnemonic==ZYDIS_MNEMONIC_POP && ins.operand_count_visible==1)
        return ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && win64_nonvolatile_gpr(ops[0].reg.value);
    return ins.mnemonic==ZYDIS_MNEMONIC_ADD && ins.operand_count_visible==2 &&
        ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[0].reg.value==ZYDIS_REGISTER_RSP &&
        ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && ops[1].imm.value.s>0;
}

std::string exception_import(const Image &im,std::uint32_t ip,const ZydisDecodedInstruction &ins,
                             const ZydisDecodedOperand &operand,std::optional<std::uint32_t> direct) {
    auto symbol=direct ? import_thunk_name(im,*direct) : import_target(im,ip,ins,operand);
    const auto bang=symbol.find('!');
    for (std::size_t i=0;i<symbol.size() && i<bang;++i)
        if (symbol[i]>='A' && symbol[i]<='Z') symbol[i]=char(symbol[i]-'A'+'a');
    return symbol;
}

const ExceptionPaths::Path *covering_pad(const std::vector<ExceptionPaths::Path> &pads,
                                        std::uint32_t ip,std::uint32_t next) {
    const auto after=std::upper_bound(pads.begin(),pads.end(),ip,
        [](auto pc,const auto &pad){return pc<pad.begin;});
    return after!=pads.begin() && next<=(after-1)->end ? &*(after-1) : nullptr;
}

// Follow local branches from a validated handler, never an arbitrary
// byte window. FH3 return PCs still need a separate owner boundary check.
struct HandlerExits {
    const Image &im;
    unsigned left=16384;
    const std::vector<ExceptionPaths::Path> *pads=nullptr;
    bool cleanup=false;
    void describe(ExceptionPaths::Path &p,bool msvc,unsigned outer=0,
                  const Image::RuntimePiece *owner=nullptr,std::uint32_t info=0,
                  const ExceptionPaths *nested=nullptr) {
        if (!owner && !cleanup && im.nonreturning_imports().unwinds.empty() &&
            (!msvc || im.nonreturning_imports().raises.empty())) return;
        if (!left) { p.exits_incomplete=true; p.detail+="; handler exit scan budget exhausted"; return; }
        const auto piece=im.runtime_piece(p.entry);
        if (!piece) return;
        const auto begin=piece->begin,end=piece->end;
        if (owner && !nested) {
            // The same handler code can be reused by unrelated functions.
            // Require this exact FH3 FuncInfo on the child runtime row.
            if (piece->entry!=p.entry || !im.readonly_section(piece->handler_data,4) ||
                data(im,piece->handler_data).word()!=info ||
                owner_language(im,*piece,personality(im,piece->handler))!=Language::Fh3)
                owner=nullptr;
        }
        // A shared RET can return two different addresses. Visiting it
        // with one incoming RAX must not consume the other incoming path.
        struct ExitState {
            std::uint32_t ip,continuation;
            unsigned zero;
            std::uint16_t link=0;
        };
        xref::ProofQueue<ExitState,16384,48,128> visited(left,end-begin>2048);
        xref::TransferFrontier<ExitState> work;
        if (nested) {
            // A nested FH4 resume starts with fresh registers. Only seed
            // explicitly verified, local resume PCs, never cleanup entries.
            for (const auto &action:nested->paths) for (auto pc:action.continuations)
                if (pc>begin && pc<end) work.schedule({pc,0,0});
        }
        work.active={p.entry,0,0};
        std::vector<std::uint32_t> rethrows,other_inputs;
        std::unordered_set<std::uint32_t> return_pcs;
        bool resume=false,freed=false,linear=true;
        unsigned ended=0;
        const auto finish=[&](bool exhausted) {
            // One shared _CxxThrowException call may also receive fresh
            // objects. Include every incoming continuation at that PC,
            // including ones visited before the first rethrow.
            if (!rethrows.empty()) std::ranges::sort(other_inputs);
            for (auto site:rethrows) {
                const bool mixed=exhausted || std::ranges::binary_search(other_inputs,site);
                p.detail+=(mixed ? "; possible rethrow at " : "; rethrow at ")+at(site);
                if (outer) p.detail+="; enclosing try #"+std::to_string(outer);
            }
            if (exhausted) {
                p.exits_incomplete=true;
                p.detail+="; handler exit scan budget exhausted";
            }
        };
        using Step=xref::TransferStep;
        auto locate=[&](const ExitState &s)->std::optional<xref::TransferSite> {
            if (s.ip<begin || s.ip>=end) return xref::TransferSite{};
            const auto hash=(s.ip*0x9e3779b9u) ^ (s.continuation*0x85ebca6bu) ^ (s.zero*0xc2b2ae35u);
            const auto before=visited.size;
            if (!visited.admit(s.ip,hash>>20,[&](const ExitState &v) {
                return v.continuation==s.continuation && v.zero==s.zero;
            },[&](std::uint16_t head,unsigned) { return ExitState{s.ip,s.continuation,s.zero,head}; })) return {};
            if (visited.size==before) return xref::TransferSite{};
            --left;
            return xref::TransferSite{s.ip,begin,end};
        };
        auto apply=[&](std::uint32_t ip,const xref::TransferDecode::Data *row) {
            if (!row) return Step::Done;
            auto &continuation=work.active.continuation;
            auto &zero=work.active.zero;
            const auto &ins=row->ins;
            const auto &ops=row->ops;
            if (continuation && ins.mnemonic==ZYDIS_MNEMONIC_RET && !ins.operand_count_visible &&
                ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
                return_pcs.insert(continuation).second)
                p.continuations.push_back(continuation);
            if (terminal_instruction(ins,im.pe.subsystem) || ins.meta.category==ZYDIS_CATEGORY_INTERRUPT) return Step::Done;
            const auto next=ip+ins.length;
            const bool branch=ins.meta.category==ZYDIS_CATEGORY_COND_BR;
            const bool jump=ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR;
            if (cleanup && linear) {
                if (branch || jump) linear=false;
                else if (ended && ins.meta.category!=ZYDIS_CATEGORY_CALL && ins.mnemonic!=ZYDIS_MNEMONIC_NOP)
                    linear=ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
                        (ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                         ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,ops[0].reg.value)!=ZYDIS_REGISTER_RSP);
            }
            const bool carry=ins.mnemonic==ZYDIS_MNEMONIC_NOP || (ins.raw.imm[0].is_relative &&
                (ins.mnemonic==ZYDIS_MNEMONIC_JMP || (branch && visible_data(ins))));
            if (owner) {
                // Carry a PC only over ordinary relative JMP/Jcc. Calls,
                // implicit register effects and indirect transfers cannot
                // certify that this is still the funclet's return value.
                if (!carry && !restores_stack(ins,ops)) continuation=0;
                if (ins.mnemonic==ZYDIS_MNEMONIC_LEA && ins.operand_count_visible==2 &&
                    ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[0].reg.value==ZYDIS_REGISTER_RAX &&
                    ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY && ops[1].mem.base==ZYDIS_REGISTER_RIP &&
                    ops[1].mem.index==ZYDIS_REGISTER_NONE && ins.address_width==64) {
                    const auto dst=std::int64_t(next)+ops[1].mem.disp.value;
                    if (owner->entry<dst && dst<owner->entry_end) continuation=static_cast<std::uint32_t>(dst);
                }
            }
            if (branch || jump || ins.meta.category==ZYDIS_CATEGORY_CALL) {
                if (!ins.operand_count_visible || ins.meta.branch_type==ZYDIS_BRANCH_TYPE_FAR) return Step::Done;
                std::optional<std::uint32_t> direct;
                if (ins.raw.imm[0].is_relative) {
                    const auto dst=std::int64_t(next)+ins.raw.imm[0].value.s;
                    if (dst<0 || dst>=im.pe.image_size) return Step::Done;
                    direct=static_cast<std::uint32_t>(dst);
                }
                if ((branch || jump) && direct && begin<=*direct && *direct<end) {
                    work.schedule({*direct,continuation,jump && carry ? zero : 0});
                }
                if (!branch) {
                    const auto symbol=exception_import(im,ip,ins,ops[0],direct);
                    const bool vc=pe_cxx_throw(symbol) || (msvc && direct && zero==3 &&
                        NoReturnCalls(im).cpp_throw_wrapper(*direct));
                    const auto abi=pe_exception_symbol(symbol);
                    const bool gnu=abi=="__cxa_rethrow";
                    const bool unwind=abi=="_Unwind_Resume";
                    // Setting both null arguments clears any carried
                    // return PC, so this state is unique per rethrow.
                    if (msvc && zero!=3) other_inputs.push_back(ip);
                    if (msvc && vc && zero==3) rethrows.push_back(ip);
                    if (!msvc && gnu) {
                        p.detail+="; rethrow at "+at(ip);
                        if (pads) {
                            // GCC's rethrow call may itself have an LSDA
                            // record for an enclosing cleanup or catch.
                            if (const auto pad=covering_pad(*pads,ip,next))
                                p.detail+=" -> landing pad "+at(pad->entry);
                        }
                    }
                    // An inner and an outer catch can unwind in one
                    // straight-line cleanup tail. Do not join sites
                    // reached through different successors.
                    if (cleanup && abi=="__cxa_end_catch") {
                        if (!ended || (linear && ended<4))
                            p.detail+=(ended ? "; next end_catch at " : "; end_catch at ")+at(ip);
                        ++ended;
                    } else if (ended) linear=false;
                    if (cleanup && !freed && abi=="__cxa_free_exception") {
                        p.detail+="; free_exception at "+at(ip);
                        freed=true;
                    }
                    if (!msvc && !resume && unwind) {
                        p.detail+="; resumes unwind at "+at(ip);
                        resume=true;
                    }
                    if (jump || vc || gnu || unwind || abi=="__cxa_throw" || abi=="_ZSt9terminatev" ||
                        (abi=="__cxa_call_terminate" && symbol.starts_with("libstdc++-6.dll!"))) return Step::Done;
                }
            }
            const auto arg=msvc ? null_argument(ins,ops) : 0u;
            if (!carry || branch) zero=arg ? zero|arg : 0;
            work.active.ip=next;
            return Step::Advance;
        };
        finish(!work.run(im,nullptr,locate,apply));
    }
};

template<class Visit>
void describe_tries(ExceptionPaths &out,std::vector<TryBlock> &tries,StateMap &map,std::uint32_t end,Visit visit) {
    std::vector<unsigned> order,stack;
    if (!tries.empty()) {
        map.state_order(end);
        map.index(out.paths.size());
    }
    for (unsigned i=0;i<tries.size();++i) order.push_back(i);
    std::sort(order.begin(),order.end(),[&](auto i,auto j) {
        const auto &a=tries[i],&b=tries[j];
        return a.lo!=b.lo ? a.lo<b.lo : a.last>b.last;
    });
    for (const auto i:order) {
        auto &t=tries[i];
        std::string detail;
        if (tries.size()>1) detail="; try #"+std::to_string(i+1);
        while (!stack.empty() && tries[stack.back()].last<t.lo) stack.pop_back();
        if (!stack.empty()) {
            const auto parent=stack.back();
            const auto &p=tries[parent];
            if (t.last<=p.hi && t.lo>p.lo) {
                detail+=" in try #"+std::to_string(parent+1)+" ("+states(p.lo,p.hi)+")";
                t.outer=parent+1;
            } else if (t.lo>p.hi && t.last<=p.last) {
                detail+=" in catch of #"+std::to_string(parent+1)+" (states "+std::to_string(p.hi+1)+".."+
                        std::to_string(p.last)+")";
                t.outer=p.outer;
            }
        }
        stack.push_back(i);
        for (std::size_t j=0;j<t.count;++j) {
            auto &path=out.paths[t.first+j];
            path.detail+=detail;
            if (t.count>1) path.detail+="; clause "+std::to_string(j+1)+"/"+std::to_string(t.count);
            map.describe(path,t.lo,t.hi+1);
            visit(path,t.outer);
        }
    }
}

// Zero denotes state -1. Every other value encodes a state plus one.
// Enumerating the unwind tree once makes even noncontiguous descendant
// states a single interval in preorder. A cleanup is active wherever it
// lies on the unwind chain, including through entries without actions.
struct UnwindStep {
    unsigned parent;
    std::size_t action; // path index + 1, zero for an empty action
};
void describe_cleanups(ExceptionPaths &out,const std::vector<UnwindStep> &steps,StateMap &map,std::uint32_t end) {
    if (steps.empty()) return;
    struct Node { unsigned begin=0,size=0,nearest=0; };
    std::vector<Node> tree(steps.size()+1);
    index_subtrees(0,static_cast<unsigned>(tree.size()),
        [&](unsigned v) { return steps[v-1].parent; },
        [&](unsigned v) { return TreeSlots{tree[v].begin,tree[v].size}; });
    map.prepare(end,[&](unsigned state) {
        return state<steps.size() ? tree[state+1].begin : UINT32_MAX;
    });
    map.index(steps.size());
    for (unsigned i=0;i<steps.size();++i) {
        const auto [parent,action]=steps[i];
        const auto next=tree[parent].nearest;
        auto &node=tree[i+1];
        node.nearest=action ? i+1 : next;
        if (!action) continue;
        auto &path=out.paths[action-1];
        if (!path.detail.empty()) path.detail+="; ";
        path.detail+="unwind state "+std::to_string(i)+" -> "+(parent ? std::to_string(parent-1) : "-1");
        if (next)
            path.detail+="; next cleanup state "+std::to_string(next-1)+" at "+at(out.paths[steps[next-1].action-1].entry);
        map.describe(path,node.begin,node.begin+node.size);
    }
}

// SCOPE_TABLE_AMD64 stores half-open PC ranges, not instruction spans.
// Clang can put EndAddress one byte past a call's return PC. Only check
// instruction boundaries at the start of a scope and at __except entries.
struct ScopePc { std::uint32_t begin,end,ip; };
void check_scope_pcs(const Image &im,std::vector<ScopePc> &pcs,
                     std::vector<std::uint32_t> *interior=nullptr) {
    std::sort(pcs.begin(),pcs.end(),[](auto a,auto b) {
        return a.begin!=b.begin ? a.begin<b.begin : a.ip<b.ip;
    });
    Budget budget;
    std::uint32_t first=0,ip=0,previous=0;
    std::span<const std::uint8_t> bytes;
    for (const auto &p:pcs) {
        if (first!=p.begin) {
            first=ip=p.begin;
            const auto size=p.end-p.begin;
            bytes=im.at(ip,true);
            require(size<=bytes.size() && im.contiguous_code(ip,size));
            bytes=bytes.first(size);
        }
        if (previous==p.ip) continue;
        do {
            // Returned PCs are independent, inferred return addresses.
            // An interior PC rejects that candidate only. Explicit SEH
            // and FH4 records must still validate as a complete table.
            if (ip>p.ip && interior) { interior->push_back(p.ip); break; }
            budget.take(1);
            ZydisDecodedInstruction ins;
            require(ip<=p.ip);
            require(intel_decoder().read(bytes,ins,nullptr));
            previous=ip;
            ip+=ins.length;
            bytes=bytes.subspan(ins.length);
        } while (previous<p.ip);
    }
}

// Check the inferred candidates together in a single pass over the
// parent. A failed optional proof never drops explicit metadata.
void check_return_pcs(const Image &im,const Image::RuntimePiece &fn,
                      const std::vector<ExceptionPaths::Path *> &paths,bool roots_only) {
    std::vector<ScopePc> resumes;
    for (const auto *p:paths)
        for (auto pc:p->continuations) resumes.push_back({fn.entry,fn.entry_end,pc});
    if (resumes.empty()) return;
    try {
        std::vector<std::uint32_t> interior;
        check_scope_pcs(im,resumes,&interior);
        for (auto *p:paths) {
            std::erase_if(p->continuations,[&](auto pc) {
                return std::binary_search(interior.begin(),interior.end(),pc);
            });
            if (roots_only) continue;
            for (std::size_t i=0;i<p->continuations.size();++i)
                p->detail+=(i ? ", " : "; continues ")+at(p->continuations[i]);
        }
    } catch (const InvalidMetadata &) {
        for (auto *p:paths) p->continuations.clear();
    }
}

ExceptionPaths seh(const Image &im,const Image::RuntimePiece &fn,Reader table,Language lang,bool peer=false) {
    const bool named=lang!=Language::Unknown;
    const auto n=Budget{}.take(table.word());
    require(n && n<=table.bytes.size()/16 && im.readonly_section(fn.handler_data,4+16*n));
    struct Scope { std::uint32_t begin,end,handler,jump,parent=0; };
    std::vector<Scope> scopes;
    std::vector<unsigned> order,stack;
    std::vector<ScopePc> pcs;
    bool filtered=false;
    auto local=[&](std::uint32_t ip,std::uint32_t end) {
        require(ip && ip<end);
        if (ip>=fn.entry && end<=fn.entry_end) {
            pcs.push_back({fn.entry,fn.entry_end,ip});
            return;
        }
        const auto part=im.runtime_piece(ip);
        require(part && part->entry==fn.entry && part->handler_data==fn.handler_data && end<=part->end);
        pcs.push_back({part->begin,part->end,ip});
    };
    for (unsigned i=0;i<n;++i) {
        const Scope s{table.word(),table.word(),table.word(),table.word()};
        require(fn.handler_flags & (s.jump ? 1u : 2u));
        local(s.begin,s.end);
        if (s.jump) {
            require(s.jump!=fn.entry && (s.jump<s.begin || s.jump>=s.end));
            local(s.jump,sum(s.jump,1));
            filtered|=s.handler!=1;
        }
        // HandlerAddress==1 is EXCEPTION_EXECUTE_HANDLER only when there
        // is a jump target. A termination handler is always executable.
        if (s.handler!=1 || !s.jump) {
            require(s.handler>1 && s.handler!=fn.handler);
            const auto proc=im.runtime_piece(s.handler);
            require(!proc || (proc->entry==s.handler && proc->entry!=fn.entry));
            target(im,s.handler);
        }
        scopes.push_back(s);
        order.push_back(i);
    }
    // A lone constant filter or destructor under a private personality
    // lacks independent corroboration. Never seed roots from a layout guess.
    require(named || peer || filtered || n>1);
    check_scope_pcs(im,pcs);
    // Validate nesting in address order but preserve dispatch order in the
    // output. Split scopes may share the same filter and target. Identical
    // ranges occur when nested clauses cover exactly the same call.
    std::sort(order.begin(),order.end(),[&](auto i,auto j) {
        const auto &a=scopes[i],&b=scopes[j];
        if (a.begin!=b.begin) return a.begin<b.begin;
        return a.end!=b.end ? a.end>b.end : i>j;
    });
    for (const auto i:order) {
        auto &s=scopes[i];
        while (!stack.empty() && scopes[stack.back()].end<=s.begin) stack.pop_back();
        if (!stack.empty()) {
            const auto &parent=scopes[stack.back()];
            require(s.end<=parent.end && i<stack.back() &&
                    (s.handler!=parent.handler || s.jump!=parent.jump));
            s.parent=stack.back()+1;
        }
        stack.push_back(i);
    }
    ExceptionPaths out{peer ? "SEH layout; same handler verified" :
                       !named ? "SEH layout; personality unverified" :
                       lang==Language::GsSeh ? "SEH (__GSHandlerCheck_SEH)" : "SEH (__C_specific_handler)"};
    out.seh_roots=named || peer;
    for (unsigned i=0;i<n;++i) {
        const auto &s=scopes[i];
        auto detail="for "+interval(s.begin,s.end);
        if (n>1) detail+="; scope #"+std::to_string(i+1);
        if (s.parent) detail+=" in #"+std::to_string(s.parent);
        if (!s.jump) {
            out.paths.push_back({s.handler,"finally",std::move(detail),s.begin,s.end});
            continue;
        }
        const auto filter=s.handler==1 ? 0 : s.handler;
        if (filter) out.paths.push_back({filter,"filter",detail+"; except "+at(s.jump),s.begin,s.end});
        detail+=filter ? "; filter "+at(filter) : "; EXCEPTION_EXECUTE_HANDLER";
        out.paths.push_back({s.jump,"except",std::move(detail),s.begin,s.end,filter});
    }
    return out;
}

struct Fh4Context {
    Budget budget;
    std::array<std::uint32_t,ExceptionMetadataBudget::fh4_frames> ancestors{};
    unsigned children=ExceptionMetadataBudget::fh4_children;
    bool peer=false;
};

// A separated FuncInfo names independently based IP maps. The table
// alone cannot establish ownership: a cold .pdata row must chain back
// to the very same unwind record, not merely use the same personality.
std::optional<ScopePc> fh4_piece(const Image &im,const Image::RuntimePiece &fn,std::uint32_t pc) {
    const auto piece=im.runtime_piece(pc);
    if (!piece || piece->entry!=fn.entry || piece->handler!=fn.handler || piece->handler_data!=fn.handler_data ||
        pc<piece->begin || pc>=piece->end) return {};
    return ScopePc{piece->begin,piece->end,pc};
}

unsigned fh4_states(const Image &im,StateMap &map,Budget &budget,std::uint32_t table,
                    std::uint32_t begin,std::uint32_t end,unsigned limit=65536) {
    auto ip=data(im,table);
    const auto count=budget.take(ip.compressed());
    auto address=begin;
    for (auto i=0u;i<count;++i) {
        address=sum(address,ip.compressed());
        const auto state=ip.compressed();
        require(address<=end && state<=limit);
        map.changes.push_back({address,state});
    }
    return count;
}

enum class SplitMap { Unverified, Mapped, Empty };
SplitMap fh4_separated(const Image &im,const Image::RuntimePiece &fn,StateMap &map,Budget &budget,
                       std::uint32_t ipmap,std::uint32_t uw,bool expand) {
    auto segments=data(im,ipmap);
    struct Part { std::uint32_t entry,table; };
    std::vector<Part> parts;
    std::uint32_t primary=0;
    const auto count=budget.take(segments.compressed());
    if (!count && expand && segments.pos-ipmap==1) return SplitMap::Empty;
    for (auto n=count;n;--n) {
        const auto entry=segments.word(),table=segments.word();
        if (entry==fn.entry) { require(!primary); primary=table; }
        if (expand) parts.push_back({entry,table});
    }
    if (!parts.empty()) try {
        std::sort(parts.begin(),parts.end(),[](auto a,auto b){return a.entry<b.entry;});
        const auto limit=uw ? std::min(65536u,data(im,uw).compressed()) : 65536u;
        std::uint32_t previous=0;
        unsigned local=0;
        Budget extra;
        for (const auto &part:parts) {
            require(part.entry>=previous);
            const auto range=fh4_piece(im,fn,part.entry);
            require(range && range->begin==part.entry);
            const auto n=fh4_states(im,map,extra,part.table,range->begin,range->end,limit);
            if (part.entry==fn.entry) local=n;
            // No implicit carry of the last active state into a gap or
            // into the prefix preceding the next fragment's first PC.
            map.changes.push_back({range->end,0});
            previous=range->end;
        }
        budget.take(local);
        return SplitMap::Mapped;
    } catch (const InvalidMetadata &) {
        // Preserve independently valid hot ranges. An invalid secondary
        // record cannot authorize any of the separated entry points.
        map.changes.clear();
    }
    if (primary) fh4_states(im,map,budget,primary,fn.entry,fn.entry_end);
    return SplitMap::Unverified;
}

// An FH4 child carries its own FuncInfo. Sharing a language wrapper or
// simply landing in a row with the right code address is insufficient.
bool same_msvc_layout(const Image &,const Image::RuntimePiece &,bool,std::uint32_t);
struct CatchInfo { Image::RuntimePiece row; std::uint32_t info; bool named; };
std::optional<CatchInfo> fh4_catch(const Image &im,std::uint32_t entry,bool allow_private=false) {
    const auto child=im.runtime_piece(entry);
    if (!child || child->entry!=entry || !child->handler || !child->handler_data) return {};
    const auto lang=owner_language(im,*child,personality(im,child->handler));
    const bool named=lang==Language::Fh4;
    if (!named && (!allow_private || lang!=Language::Unknown)) return {};
    const auto info=data(im,child->handler_data).word();
    const auto flags=data(im,info).word(1);
    if (!(flags&1)) return {};
    // The child can use a different routine from the parent. Verify it
    // independently. A private catch can never act as a typed witness.
    if (!named && ((flags&0x82) || !(flags&0x18) || !same_msvc_layout(im,*child,false,info))) return {};
    return CatchInfo{*child,info,named};
}

struct FrameResult { unsigned width=0; std::int64_t offset=0; };

// A legitimately empty separated IP map has no protected PCs to report.
// Each leaf catch can still select its sole explicit slot. For a funclet
// without a language handler, match the actual prologue to all its unwind
// codes; missing or malformed .pdata is never a substitute for this.
bool returns_slot_zero(const Image &im,const Image::RuntimePiece &row,FrameResult &result) {
    if (row.begin!=row.entry || row.end-row.begin>128 || !im.contiguous_code(row.begin,row.end-row.begin))
        return false;
    std::array<ZydisRegister,8> saved;
    std::array<Image::FrameOp,9> frame;
    unsigned pushed=0,ops_used=0;
    auto base=ZYDIS_REGISTER_NONE;
    std::int64_t allocation=0;
    bool zero=false;
    for (auto pc=row.begin;pc<row.end;) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE]{};
        if (!intel_decoder().read(im.at(pc,true),ins,ops) || ins.length>row.end-pc) return false;
        pc+=ins.length;
        const auto &a=ops[0],&b=ops[1];
        const auto m=ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_ENDBR64) continue;
        if (m==ZYDIS_MNEMONIC_RET)
            return zero && !pushed && !allocation && !ins.operand_count_visible &&
                   ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
                   (row.handler || (base!=ZYDIS_REGISTER_NONE && !row.handler_data &&
                    im.matches_frame(row.begin,row.end,std::span(frame).first(ops_used))));
        if (!zero && !pushed && !allocation && m==ZYDIS_MNEMONIC_MOV &&
            a.type==ZYDIS_OPERAND_TYPE_MEMORY && a.size==64 && a.mem.base==ZYDIS_REGISTER_RSP &&
            a.mem.index==ZYDIS_REGISTER_NONE && a.mem.segment==ZYDIS_REGISTER_SS &&
            a.mem.disp.value>=8 && a.mem.disp.value<=32 && b.type==ZYDIS_OPERAND_TYPE_REGISTER) continue;
        // RDX is the parent frame. A catch can copy a value there before
        // returning. Do not accept arbitrary stores or an altered base.
        if (!zero && base!=ZYDIS_REGISTER_NONE && m==ZYDIS_MNEMONIC_MOV && ins.address_width==64) {
            if (a.type==ZYDIS_OPERAND_TYPE_MEMORY && a.mem.base==base && a.mem.index==ZYDIS_REGISTER_NONE &&
                (a.mem.segment==ZYDIS_REGISTER_SS || a.mem.segment==ZYDIS_REGISTER_DS) && a.mem.disp.value>=0 &&
                (a.size==32 || a.size==64) && !result.width &&
                (b.type==ZYDIS_OPERAND_TYPE_REGISTER || b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE)) {
                result={a.size,a.mem.disp.value};
                continue;
            }
            if (a.type==ZYDIS_OPERAND_TYPE_REGISTER && (a.size==32 || a.size==64) &&
                b.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                const auto dst=ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,a.reg.value);
                if (dst>=ZYDIS_REGISTER_RAX && dst<=ZYDIS_REGISTER_R15 && dst!=ZYDIS_REGISTER_RSP &&
                    dst!=ZYDIS_REGISTER_RDX && !win64_nonvolatile_gpr(dst)) continue;
            }
        }
        if (a.type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
        const auto reg=a.reg.value;
        if (!zero && m==ZYDIS_MNEMONIC_PUSH && !allocation && pushed<saved.size() &&
            a.size==64 && win64_nonvolatile_gpr(reg)) {
            frame[ops_used++]={Image::FrameOp::Push,pc-row.begin,static_cast<unsigned>(ZydisRegisterGetId(reg)),0};
            saved[pushed++]=reg;
        }
        else if (zero && m==ZYDIS_MNEMONIC_POP && !allocation && pushed && reg==saved[pushed-1]) --pushed;
        else if (reg==ZYDIS_REGISTER_RSP && b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && b.imm.value.s>0) {
            if (!zero && m==ZYDIS_MNEMONIC_SUB && !allocation) {
                allocation=b.imm.value.s;
                frame[ops_used++]={Image::FrameOp::Allocate,pc-row.begin,0,static_cast<unsigned>(allocation)};
            }
            else if (zero && m==ZYDIS_MNEMONIC_ADD && allocation==b.imm.value.s) allocation=0;
            else return false;
        } else if (!zero && m==ZYDIS_MNEMONIC_MOV && pushed && reg==saved[pushed-1] &&
                   base==ZYDIS_REGISTER_NONE && b.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                   b.reg.value==ZYDIS_REGISTER_RDX) base=reg;
        else if (!zero && (reg==ZYDIS_REGISTER_RAX || reg==ZYDIS_REGISTER_EAX) &&
                 ((m==ZYDIS_MNEMONIC_MOV && b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !b.imm.value.u) ||
                  (m==ZYDIS_MNEMONIC_XOR && b.type==ZYDIS_OPERAND_TYPE_REGISTER && reg==b.reg.value))) zero=true;
        else return false;
    }
    return false;
}

// Sibling catches may have distinct resume thunks feeding one common
// result load. Check every hop against the owning row. No intervening
// stack adjustment, conditional transfer or unrelated load is allowed.
bool reads_frame_result(const Image &im,const Image::RuntimePiece &fn,std::uint32_t pc,
                        FrameResult result,std::vector<ScopePc> &checks) {
    for (unsigned i=0;i<4;++i) {
        const auto row=fh4_piece(im,fn,pc);
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE]{};
        if (!row || !intel_decoder().read(im.at(pc,true),ins,ops) || ins.length>row->end-pc) return false;
        if (i) checks.push_back(*row);
        if (ins.mnemonic==ZYDIS_MNEMONIC_JMP && ins.raw.imm[0].is_relative) {
            const auto target=std::int64_t(pc)+ins.length+ins.raw.imm[0].value.s;
            if (target<=0 || target>=im.pe.image_size) return false;
            pc=static_cast<std::uint32_t>(target);
            continue;
        }
        const auto &a=ops[0],&b=ops[1];
        return ins.mnemonic==ZYDIS_MNEMONIC_MOV && ins.address_width==64 &&
               a.type==ZYDIS_OPERAND_TYPE_REGISTER && b.type==ZYDIS_OPERAND_TYPE_MEMORY &&
               ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,a.reg.value)!=ZYDIS_REGISTER_RSP &&
               b.mem.base==ZYDIS_REGISTER_RSP && b.mem.index==ZYDIS_REGISTER_NONE &&
               b.mem.segment==ZYDIS_REGISTER_SS && b.mem.disp.value==result.offset && b.size==result.width;
    }
    return false;
}
ExceptionPaths fh4(const Image &im,const Image::RuntimePiece &fn,std::uint32_t info,bool named,bool roots_only,
                   Fh4Context &context,unsigned depth=0,bool include_nested=false) {
    context.ancestors[depth]=info;
    auto &budget=context.budget;
    auto f=data(im,info);
    const auto flags=f.word(1);
    require(!(flags&128));
    if (flags&4) f.compressed();
    const auto uw=flags&8 ? f.word() : 0, tb=flags&16 ? f.word() : 0, ipmap=f.word();
    if (flags&1) f.compressed();
    // FH4 has no format magic. A private personality requires corroborating
    // try, state, target and continuation records before displaying addresses.
    const bool peer=!named && context.peer;
    // A private layout can describe object records without establishing
    // any control-flow fact. A proposed witness, promoted owner or root
    // scan must also verify the unwind links and instruction boundaries.
    const bool verify_private=!named && (peer || roots_only);
    require(named || ((tb || (peer && uw)) && ipmap && !(flags&2) && (!(flags&1) || peer)));
    if (verify_private) require((!tb || (fn.handler_flags&1)) && (!uw || (fn.handler_flags&2)));
    SplitMap split=SplitMap::Unverified;
    bool continuation=false;
    StateMap map;
    if (ipmap && (flags&2)) split=fh4_separated(im,fn,map,budget,ipmap,uw,!(flags&1) && (!roots_only || tb));
    else if (ipmap) fh4_states(im,map,budget,ipmap,fn.entry,fn.entry_end);
    const bool located_state=std::any_of(map.changes.begin(),map.changes.end(),[](auto s){return s.encoded!=0;});
    ExceptionPaths out{named ? "MSVC FH4" : peer ? "FH4 layout; same handler verified" :
                                                  "FH4 layout; personality unverified"};
    // A nested catch may resume *inside the catch funclet*. Its own
    // state map and its own .pdata row must witness the transfer. Do not
    // borrow ranges or a continuation base from the parent. A separated
    // function requires a matching chain and explicit image-relative PCs.
    out.msvc_roots=(named || (peer && located_state)) && !(flags&3);
    out.cleanup_only=out.msvc_roots && !tb;
    const bool parent=out.msvc_roots && located_state && tb && fn.entry==fn.begin && fn.entry_end==fn.end;
    bool no_slots=false;
    const bool separated=split!=SplitMap::Unverified;
    bool witnessed=(named || peer) && tb && ((separated && (fn.handler_flags&1)) ||
                                   ((flags&3)==1 && fn.entry==fn.begin && fn.entry_end==fn.end));
    if (witnessed && split!=SplitMap::Empty) map.state_order(fn.entry_end);
    std::vector<ScopePc> resumes;
    std::vector<TryBlock> blocks;
    Fh4Context slot_proof;
    if (tb) {
        auto tries=data(im,tb);
        for (auto n=budget.take(tries.compressed());n;--n) {
            const auto lo=tries.compressed(),hi=tries.compressed(),last=tries.compressed();
            require(lo<=hi && hi<=last && last<65536);
            if (witnessed && split!=SplitMap::Empty) {
                const auto state=std::lower_bound(map.ranks.begin(),map.ranks.end(),lo);
                witnessed=state!=map.ranks.end() && *state<=hi;
            }
            auto handlers=data(im,tries.word());
            const auto count=budget.take(handlers.compressed());
            require(count!=0);
            if (!roots_only || parent) blocks.push_back({lo,hi,last,out.paths.size(),count});
            for (unsigned j=0;j<count;++j) {
                const auto h=handlers.word(1), continuations=(h>>4)&3u;
                require(!(h&192) && continuations<=2);
                no_slots|=continuations==0;
                if (h&1) handlers.compressed();
                const auto name=type_name(im,h&2 ? handlers.word() : 0);
                if (h&4) handlers.compressed();
                const auto dest=handlers.word();
                catch_target(im,dest);
                if (!named) require(dest!=fn.entry);
                if (dest==fn.entry) witnessed=false;
                FrameResult result;
                if (witnessed && split==SplitMap::Empty) {
                    witnessed=false;
                    if (n==1 && count<=slot_proof.children && continuations==1 && (h&8)) try {
                        const auto row=im.runtime_piece(dest);
                        if (row && row->entry==dest && returns_slot_zero(im,*row,result)) {
                            if (!row->handler) witnessed=true;
                            else if (const auto child=fh4_catch(im,dest); child && !(data(im,child->info).word(1)&2)) {
                                const auto nested=fh4(im,child->row,child->info,true,true,slot_proof);
                                witnessed=nested.paths.empty();
                            }
                        }
                    } catch (const InvalidMetadata &) {}
                }
                ExceptionPaths::Path path{dest,"catch",name+"; "+states(lo,hi)};
                for (unsigned k=0;k<continuations;++k) {
                    const auto addr=h&8 ? handlers.word() : sum(fn.entry,handlers.compressed());
                    target(im,addr);
                    if (separated && witnessed) {
                        // Some cold epilogues have no state changes and
                        // hence no IP-map entry. The chain still identifies
                        // their exact owner and instruction interval.
                        const auto row=fh4_piece(im,fn,addr);
                        if (!(h&8) || !row || addr==fn.entry ||
                            (result.width && !reads_frame_result(im,fn,addr,result,resumes))) witnessed=false;
                        else resumes.push_back(*row);
                    } else if (addr<fn.entry || addr>=fn.entry_end) {
                        require(named && (flags&3));
                        witnessed=false;
                    } else if (out.msvc_roots || witnessed || verify_private) {
                        if (!named) require(addr!=fn.entry);
                        resumes.push_back({fn.entry,fn.entry_end,addr});
                    }
                    continuation=true;
                    path.continuations.push_back(addr);
                    path.detail+=(k ? ", " : "; continues ")+at(addr);
                }
                out.paths.push_back(std::move(path));
            }
        }
    }
    // A catch that exits by throwing can have no ordinary continuation.
    // It is not itself a witness. A different typed record on this
    // handler must certify the layout. Unlocated tables remain purely
    // descriptive and cannot seed analysis roots or protected ranges.
    require(named || (tb ? !out.paths.empty() && (peer || (located_state && continuation)) : peer));
    if (!resumes.empty() && (verify_private || out.msvc_roots || witnessed)) {
        check_scope_pcs(im,resumes);
        if (witnessed) out.msvc_roots=true;
    }
    if (!roots_only || (parent && no_slots)) {
        // Some large catch funclets return an address instead of an
        // index. Only follow these when the nested state graph verifies
        // its own resumes. Keep optional display work out of both the
        // metadata budget and the xref proof's instruction budget.
        HandlerExits exits{im},returns{im};
        Fh4Context proof;
        std::vector<ExceptionPaths::Path *> returned;
        describe_tries(out,blocks,map,fn.entry_end,[&](auto &p,unsigned outer) {
            if (parent && p.continuations.empty() && (p.begin || !p.ranges.empty()) &&
                proof.children && proof.budget.left && returns.left) {
                try {
                    if (const auto child=fh4_catch(im,p.entry,peer)) {
                        --proof.children;
                        proof.peer=!child->named;
                        const auto nested=fh4(im,child->row,child->info,child->named,true,proof);
                        if (nested.msvc_roots) {
                            returns.describe(p,true,outer,&fn,0,&nested);
                            if (!p.continuations.empty()) returned.push_back(&p);
                            return;
                        }
                    }
                } catch (const InvalidMetadata &) {}
            }
            if (!roots_only) exits.describe(p,true,outer);
        });
        check_return_pcs(im,fn,returned,roots_only);
    }
    if (uw) {
        auto entries=data(im,uw);
        const auto count=budget.take(entries.compressed());
        // The displacement is in bytes. An edge to state -1 lands
        // before entry zero, in the count prefix. MSVC may target its
        // first byte even when the compressed count spans several.
        const auto first=entries.pos;
        std::vector<std::uint32_t> starts{uw};
        std::vector<UnwindStep> steps;
        bool linked=true;
        for (const auto &change:map.changes) if (change.encoded>count) linked=false;
        for (unsigned i=0;i<count;++i) {
            const auto start=entries.pos,code=entries.compressed(),kind=code&3,delta=code>>2;
            const auto origin=start-delta;
            const auto offset=origin>=uw && origin<first ? uw : origin;
            const auto previous=std::lower_bound(starts.begin(),starts.end(),offset);
            if (!delta || delta>start || previous==starts.end() || *previous!=offset) linked=false;
            if (linked && !roots_only)
                steps.push_back({static_cast<unsigned>(previous-starts.begin()),kind ? out.paths.size()+1 : 0});
            starts.push_back(start);
            if (!kind) continue;
            const auto dest=entries.word();
            catch_target(im,dest);
            std::string object;
            if (kind<3) {
                const auto offset=entries.compressed();
                object=std::string(kind==1 ? "object at frame+" : "object pointer at frame+")+"0x"+hex_rva(offset);
            }
            out.paths.push_back({dest,"cleanup",std::move(object)});
        }
        // The unwind map must agree with the states even when the
        // personality was corroborated by a different runtime row.
        require(linked || (!named && !verify_private));
        if (linked && !roots_only) describe_cleanups(out,steps,map,fn.entry_end);
    }
    if (!named) require(!out.paths.empty());
    if (split==SplitMap::Empty && out.msvc_roots) {
        if (std::any_of(out.paths.begin(),out.paths.end(),[](const auto &p){return p.kind!="catch";}))
            out.msvc_roots=false;
        else out.format+=out.paths.size()==1 ? "; catch returns slot 0; protected PCs unknown" :
                                              "; each catch returns slot 0; protected PCs unknown";
    }
    if ((flags&2) && continuation && !out.msvc_roots) out.format+="; separated continuations unverified";
    // FH4 gives a catch with its own try or cleanup an independent
    // FuncInfo. Link its actions for navigation, but never transplant
    // the child's state numbers, PC ranges or entry roots into the parent.
    // A descriptive outer FH4 layout may still point to a child whose
    // independently identified handler and metadata establish its actions.
    if (include_nested) for (auto &p:out.paths) {
        if (p.kind!="catch") continue;
        if (!context.children || !budget.left) {out.split_incomplete=true;break;}
        --context.children;
        try {
            const auto child=fh4_catch(im,p.entry,true);
            if (!child) continue;
            const auto limit=context.ancestors.begin()+depth+1;
            if (limit==context.ancestors.end() ||
                std::find(context.ancestors.begin(),limit,child->info)!=limit) {
                out.split_incomplete=true;
                continue;
            }
            const auto old_peer=context.peer;
            context.peer=!child->named;
            try {
                auto nested=fh4(im,child->row,child->info,child->named,false,context,depth+1,true);
                p.nested=std::move(nested.paths);
                p.nested_parent_unverified=!named && !peer;
                out.split_incomplete|=nested.split_incomplete;
            } catch (const InvalidMetadata &) { out.split_incomplete=true; }
            context.peer=old_peer;
        } catch (const InvalidMetadata &) {
            // A malformed child cannot invalidate its parent's own actions.
            out.split_incomplete=true;
        }
    }
    return out;
}

bool fh3_magic(std::uint32_t value) {
    // EHFlags and the exception-specification list were appended to
    // FuncInfo. Only its common seven-word prefix is consumed below.
    const auto magic=value&0x1fffffffu;
    return magic>=0x19930520 && magic<=0x19930522;
}
ExceptionPaths fh3(const Image &im,const Image::RuntimePiece &fn,std::uint32_t info,bool named,bool roots_only) {
    auto f=data(im,info);
    require(fh3_magic(f.word()));
    Budget budget;
    const auto states_count=budget.take(f.word()),uw=f.word(),count=budget.take(f.word()),tb=f.word();
    const auto ips=budget.take(f.word()),ip=f.word();
    StateMap map;
    if (ips) {
        auto records=data(im,ip);
        std::uint32_t previous=0;
        for (unsigned i=0;i<ips;++i) {
            const auto address=records.word(),state=records.word();
            require(address && address>=previous && address<=im.pe.image_size &&
                    (state==UINT32_MAX || state<states_count));
            previous=address;
            // FH3 can share one absolute IP map between the parent and its
            // catch funclets. Never stretch a range into a different row.
            if (address>=fn.entry && address<fn.entry_end) map.changes.push_back({address,state+1});
        }
    }
    ExceptionPaths out{"MSVC FH3"};
    out.msvc_roots=named;
    out.cleanup_only=named && !count;
    if (count) {
        std::vector<TryBlock> blocks;
        auto tries=data(im,tb);
        for (unsigned i=0;i<count;++i) {
            const auto lo=tries.word(),hi=tries.word(),last=tries.word(),handlers=budget.take(tries.word());
            require(lo<=hi && hi<=last && last<=states_count && handlers);
            auto h=data(im,tries.word());
            if (!roots_only) blocks.push_back({lo,hi,last,out.paths.size(),handlers});
            for (unsigned j=0;j<handlers;++j) {
                h.word();
                const auto type=h.word();
                h.word();
                const auto dest=h.word();
                h.word();
                catch_target(im,dest);
                out.paths.push_back({dest,"catch",type_name(im,type)+"; "+states(lo,hi)});
            }
        }
        const bool owner=named && std::none_of(out.paths.begin(),out.paths.end(),[&](const auto &p) {
            return p.entry==fn.entry;
        });
        HandlerExits exits{im};
        if (!roots_only) describe_tries(out,blocks,map,fn.entry_end,[&](auto &path,unsigned outer) {
            exits.describe(path,true,outer,owner ? &fn : nullptr,info);
        });
        else if (owner)
            for (auto &path:out.paths) exits.describe(path,true,0,&fn,info);
        if (owner) {
            std::vector<ExceptionPaths::Path *> returned;
            for (auto &path:out.paths) if (!path.continuations.empty()) returned.push_back(&path);
            check_return_pcs(im,fn,returned,roots_only);
        }
    }
    if (states_count) {
        auto entries=data(im,uw);
        std::vector<UnwindStep> steps;
        for (unsigned i=0;i<states_count;++i) {
            const auto parent=entries.word()+1,dest=entries.word();
            require(parent<=i);
            if (!roots_only) steps.push_back({parent,dest ? out.paths.size()+1 : 0});
            if (dest) { catch_target(im,dest); out.paths.push_back({dest,"cleanup",{}}); }
        }
        if (!roots_only) describe_cleanups(out,steps,map,fn.entry_end);
    }
    return out;
}
std::optional<std::uint32_t> landing_jump(const Image &im,std::uint32_t start,std::uint32_t end) {
    for (unsigned n=0; n<4 && start<end; ++n) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        const auto bytes=im.at(start,true);
        if (!intel_decoder().read(bytes.first(std::min<std::size_t>(bytes.size(),end-start)),ins,ops)) break;
        start+=ins.length;
        if (ins.mnemonic==ZYDIS_MNEMONIC_JMP && ins.raw.imm[0].is_relative) {
            const auto dest=std::int64_t(start)+ins.raw.imm[0].value.s;
            if (dest>=0 && dest<im.pe.image_size && !im.at(static_cast<std::uint32_t>(dest),true).empty())
                return static_cast<std::uint32_t>(dest);
        }
        if (ins.mnemonic==ZYDIS_MNEMONIC_NOP || ins.mnemonic==ZYDIS_MNEMONIC_ENDBR64) continue;
        if (ins.mnemonic!=ZYDIS_MNEMONIC_MOV || ins.operand_count_visible!=2 ||
            ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER) break;
    }
    return {};
}

// MinGW emits DW_EH_PE_indirect | pcrel | sdata4 for references to
// imported type_info. Resolve only an exact _ZTI import slot. A nonzero
// displacement alone cannot tell us a type, nor imply catch-all.
std::string gnu_type(const Image &im,Reader slot,unsigned encoding) {
    if (encoding!=0x9b) return {};
    const auto base=slot.pos;
    const auto cell=std::int64_t(base)+std::bit_cast<std::int32_t>(slot.word());
    if (cell<0 || cell>=im.pe.image_size) return {};
    const auto bytes=im.at(static_cast<std::uint32_t>(cell));
    if (bytes.size()<8) return {};
    std::uint64_t address;
    std::memcpy(&address,bytes.data(),sizeof(address));
    const auto rva=im.from_va(address);
    if (!rva) return {};
    const auto imported=im.import_slot_name(*rva);
    const auto sep=imported.find("!_ZTI");
    if (sep==imported.npos) return {};
    const auto type=std::string_view(imported).substr(sep+5);
    if (type=="i") return "int";
    if (type=="j") return "unsigned int";
    if (type=="c") return "char";
    if (type=="l") return "long";
    if (type=="m") return "unsigned long";
    if (type=="x") return "long long";
    if (type=="y") return "unsigned long long";
    if (type=="d") return "double";
    if (type=="f") return "float";
    if (type=="b") return "bool";
    if (!type.empty() && type.size()<=64 &&
        type.find_first_not_of("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_")==type.npos)
        return "_ZTI"+std::string(type);
    return {};
}

// On Win64 MinGW the landing pad receives the exception in RAX and the
// action filter in RDX. Only the selector has a known value. For a
// subsequent TEST/CMP, report both outcomes together after validating
// both paths and their LSDA records. The final JMP is ordinary control
// flow; its target is not a fresh exception entry.
struct GnuRoutes {
    // GCC can run destructors before testing the filter. Across an
    // indirect call, saved values are assumptions on the normal return
    // only. Keep them out of the general CFG and list the assumptions
    // with every group of selector routes that depends on them.
    struct Saved {
        enum Value : std::uint8_t { Unknown, Object, Filter };
        std::array<Value,16> regs{};
        std::array<std::uint32_t,3> slots{};
        std::array<std::uint32_t,4> calls{};
        unsigned count=0,preserved=0;
        std::uint32_t next=0;

        static int id(ZydisRegister reg) {
            const auto root=ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,reg);
            return root>=ZYDIS_REGISTER_RAX && root<=ZYDIS_REGISTER_R15 ? int(ZydisRegisterGetId(root)) : -1;
        }
        Value source(const ZydisDecodedOperand &op,unsigned width) const {
            if (op.type==ZYDIS_OPERAND_TYPE_REGISTER && id(op.reg.value)>=0) {
                const auto value=regs[id(op.reg.value)];
                if (op.size==64 || (op.size==32 && value==Filter)) return value;
            }
            if (op.size==64 && frame_slot(op,width) && op.mem.base==ZYDIS_REGISTER_RSP)
                for (auto value:{Object,Filter})
                    if (slots[value] && slots[value]==op.mem.disp.value) return value;
            return Unknown;
        }
        bool filter(const ZydisDecodedOperand &op,unsigned width,bool argument) const {
            // A later MOV RCX,... replaces any saved copy of the selector.
            return !(argument && op.type==ZYDIS_OPERAND_TYPE_REGISTER && id(op.reg.value)==id(ZYDIS_REGISTER_RCX)) &&
                   source(op,width)==Filter;
        }
        std::string condition() const {
            auto s="if "+at(calls[0]);
            for (unsigned i=1;i<count;++i) s+=" and "+at(calls[i]);
            s+=count==1 ? " returns preserving " : " return preserving ";
            bool first=true;
            const auto add=[&](std::string name) {
                if (!first) s+=" and ";
                first=false;
                s+=name;
            };
            for (unsigned i=0;i<regs.size();++i)
                if (preserved&(1u<<i)) add(ZydisRegisterGetString(ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,i)));
            for (auto offset:slots) if (offset) add("[rsp"+at(offset)+"]");
            return s;
        }
    };
    struct Branch;
    struct Arm {
        std::uint32_t end=0,jump=0,rethrow=0,cleanup=0;
        struct Call { std::uint32_t ip,exception; };
        std::array<Call,4> calls{};
        unsigned count=0;
        std::array<std::uint32_t,4> hops{};
        unsigned jumps=0;
        std::unique_ptr<Branch> branch;
    };
    struct Branch {
        std::uint32_t test,ip,taken,next;
        ZydisMnemonic condition;
        Arm yes,no;
        std::string predicate;
    };
    struct Route {
        ExceptionPaths::Path *pad;
        unsigned selector;
        std::uint32_t begin;
        Arm body;
        struct Release { std::uint32_t save,call,reload; };
        std::vector<Release> prefix;
        std::string condition;
        std::vector<std::uint32_t> guards;
    };
    const Image &im;
    const Image::RuntimePiece &owner;
    unsigned left=4096;
    std::vector<Route> routes;
    std::vector<ScopePc> checks;
    unsigned save_budget=1024;

    // One straight-line prefix per landing pad, shared by all its
    // selectors. Allow exactly one transition into the verified cold row.
    std::optional<Saved> saves(std::uint32_t entry,const Image::RuntimePiece *cold) {
        Saved state;
        state.regs[Saved::id(ZYDIS_REGISTER_RAX)]=Saved::Object;
        state.regs[Saved::id(ZYDIS_REGISTER_RDX)]=Saved::Filter;
        auto pc=entry,hi=owner.entry_end;
        bool split=false;
        for (unsigned n=0;n<32 && save_budget && pc<hi;++n) {
            --save_budget;
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE]{};
            if (!intel_decoder().read(im.at(pc,true),ins,ops) || ins.length>hi-pc) return {};
            const auto ip=pc;
            pc+=ins.length;
            const auto m=ins.mnemonic;
            const auto &a=ops[0],&b=ops[1];
            if (m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_ENDBR64) continue;
            if (m==ZYDIS_MNEMONIC_JMP && cold && !split && ins.raw.imm[0].is_relative &&
                std::int64_t(pc)+ins.raw.imm[0].value.s==cold->entry) {
                split=true;
                pc=cold->entry;
                hi=cold->entry_end;
                continue;
            }
            if (m==ZYDIS_MNEMONIC_MOV && ins.operand_count_visible==2) {
                const auto value=state.source(b,ins.address_width);
                if (a.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                    const auto dst=Saved::id(a.reg.value);
                    if (dst<0 || dst==Saved::id(ZYDIS_REGISTER_RSP) || (a.size!=32 && a.size!=64) ||
                        (b.type==ZYDIS_OPERAND_TYPE_MEMORY && !value)) return {};
                    state.regs[dst]=value;
                    continue;
                }
                // No indexed, overlapping or post-call writes. Neither
                // home space nor a synthetic cold prologue proves a spill.
                if (state.count || !value || state.slots[value] || a.size!=64 ||
                    !frame_slot(a,ins.address_width) || a.mem.base!=ZYDIS_REGISTER_RSP ||
                    a.mem.disp.value<32 || a.mem.disp.value>UINT32_MAX || (a.mem.disp.value&7) ||
                    state.source(a,ins.address_width)) return {};
                state.slots[value]=static_cast<std::uint32_t>(a.mem.disp.value);
                continue;
            }
            if (m==ZYDIS_MNEMONIC_CALL && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
                a.type==ZYDIS_OPERAND_TYPE_REGISTER && win64_nonvolatile_gpr(a.reg.value)) {
                if (state.count==state.calls.size() || state.source(a,ins.address_width)) return {};
                state.calls[state.count++]=ip;
                for (unsigned i=0;i<state.regs.size();++i) {
                    if (!win64_nonvolatile_gpr(ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,i))) state.regs[i]=Saved::Unknown;
                    else if (state.regs[i]) state.preserved|=1u<<i;
                }
                if (!state.slots[Saved::Object] &&
                    std::find(state.regs.begin(),state.regs.end(),Saved::Object)==state.regs.end()) return {};
                continue;
            }
            if (!state.count || (cold && !split) || (m!=ZYDIS_MNEMONIC_CMP && m!=ZYDIS_MNEMONIC_DEC &&
                m!=ZYDIS_MNEMONIC_SUB && m!=ZYDIS_MNEMONIC_CALL)) return {};
            // Ordinary end_catch prefixes also start with a spill. Only
            // look up the fixed frame for an actual callback candidate.
            if (auto last=std::max(state.slots[Saved::Object],state.slots[Saved::Filter])) {
                const auto stack=im.fixed_stack_allocation(entry);
                if (!stack || stack->begin!=owner.entry || stack->end!=owner.entry_end ||
                    std::uint64_t(last)+8>stack->bytes) return {};
            }
            state.next=ip;
            checks.push_back({owner.entry,owner.entry_end,entry});
            return state;
        }
        return {};
    }

    void trace(ExceptionPaths::Path &pad,unsigned selector,const std::vector<ExceptionPaths::Path> &pads,
               const Image::RuntimePiece *cold,bool cleanup,const Saved *saved,
               std::uint32_t start=0,Arm *arm=nullptr,unsigned depth=0) {
        if ((!selector && !cleanup) || !left) return;
        auto lo=owner.entry,hi=owner.entry_end;
        if ((arm || saved) && cold) { lo=cold->entry; hi=cold->entry_end; }
        bool argument=saved && saved->regs[Saved::id(ZYDIS_REGISTER_RCX)]==Saved::Object;
        bool modified=false,decrement=false;
        std::vector<Route::Release> prefix;
        std::vector<std::uint32_t> guards;
        const auto target_ok=[&](std::uint32_t dst) {
            if (!saved) return true;
            if (dst<saved->next || dst>=hi) return false;
            guards.push_back(dst);
            checks.push_back({lo,hi,dst});
            return true;
        };
        std::optional<unsigned> compared;
        auto pc=arm ? start : saved ? saved->next : pad.entry;
        for (unsigned n=0;n<64 && left && lo<=pc && pc<hi;++n) {
            --left;
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE]{};
            if (!intel_decoder().read(im.at(pc,true),ins,ops) || ins.length>hi-pc) return;
            const auto ip=pc;
            pc+=ins.length;
            const auto m=ins.mnemonic;
            const auto &a=ops[0],&b=ops[1];
            if (m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_ENDBR64) continue;
            std::optional<std::uint32_t> direct;
            if (ins.raw.imm[0].is_relative) {
                const auto dst=std::int64_t(pc)+ins.raw.imm[0].value.s;
                if (dst<=0 || dst>=im.pe.image_size) return;
                direct=static_cast<std::uint32_t>(dst);
            }
            // A cleanup action can precede a typed clause in the same
            // LSDA chain. Match the compiler's save, exact CRT call and
            // full-width reload as one unit. Only control flow is carried
            // through the call, not a fact about mutable memory or RDX.
            if (!arm && !saved && cleanup && !argument && m==ZYDIS_MNEMONIC_MOV &&
                a.type==ZYDIS_OPERAND_TYPE_MEMORY && b.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                b.reg.value==ZYDIS_REGISTER_RAX && a.mem.base==ZYDIS_REGISTER_RSP &&
                a.mem.index==ZYDIS_REGISTER_NONE && a.mem.segment==ZYDIS_REGISTER_SS &&
                a.mem.disp.value>=32 && !(a.mem.disp.value&7)) {
                if (prefix.size()==4 || left<2) return;
                left-=2;
                ZydisDecodedInstruction call,load;
                ZydisDecodedOperand op[ZYDIS_MAX_OPERAND_COUNT_VISIBLE]{};
                if (!intel_decoder().read(im.at(pc,true),call,op) || call.length>=hi-pc ||
                    call.mnemonic!=ZYDIS_MNEMONIC_CALL || call.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return;
                const auto reload=pc+call.length;
                std::optional<std::uint32_t> target;
                if (call.raw.imm[0].is_relative) {
                    const auto dst=std::int64_t(reload)+call.raw.imm[0].value.s;
                    if (dst<=0 || dst>=im.pe.image_size) return;
                    target=static_cast<std::uint32_t>(dst);
                }
                if (pe_exception_symbol(exception_import(im,pc,call,op[0],target))!="__cxa_end_catch" ||
                    !intel_decoder().read(im.at(reload,true),load,op) || load.length>hi-reload ||
                    load.mnemonic!=ZYDIS_MNEMONIC_MOV || op[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                    (op[0].reg.value!=ZYDIS_REGISTER_RAX && op[0].reg.value!=ZYDIS_REGISTER_RCX) ||
                    op[1].type!=ZYDIS_OPERAND_TYPE_MEMORY || op[1].mem.base!=ZYDIS_REGISTER_RSP ||
                    op[1].mem.index!=ZYDIS_REGISTER_NONE || op[1].mem.segment!=ZYDIS_REGISTER_SS ||
                    op[1].mem.disp.value!=a.mem.disp.value) return;
                for (auto site:{ip,pc,reload}) checks.push_back({lo,hi,site});
                prefix.push_back({ip,pc,reload});
                argument=op[0].reg.value==ZYDIS_REGISTER_RCX;
                modified=true;
                compared.reset();
                pc=reload+load.length;
                continue;
            }
            if (m==ZYDIS_MNEMONIC_JMP && direct) {
                if (!arm && (!prefix.empty() || !target_ok(*direct))) return;
                if (arm && arm->end) {
                    if (*direct>=owner.entry && *direct<owner.entry_end && *direct!=pad.entry) {
                        arm->jump=*direct;
                        checks.push_back({owner.entry,owner.entry_end,*direct});
                    }
                    return;
                }
                if (!arm && cold && *direct==cold->entry) { lo=cold->entry; hi=cold->entry_end; }
                if (arm && start) {
                    if (*direct<lo || *direct>=hi || arm->jumps==arm->hops.size()) return;
                    arm->hops[arm->jumps++]=*direct;
                    checks.push_back({lo,hi,*direct});
                }
                pc=*direct;
                continue;
            }
            if (m==ZYDIS_MNEMONIC_CALL && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR) {
                const auto symbol=exception_import(im,ip,ins,a,direct);
                const auto abi=pe_exception_symbol(symbol);
                if (!arm) {
                    if (!argument) return;
                    if (selector) {
                        if (abi!="__cxa_begin_catch") return;
                    } else if ((!saved && prefix.empty()) || abi!="_Unwind_Resume") return;
                    routes.push_back({&pad,selector,ip,{},std::move(prefix),
                                      saved ? saved->condition() : std::string{},std::move(guards)});
                    checks.push_back({lo,hi,ip});
                    if (!selector) return;
                    arm=&routes.back().body;
                } else if (arm->end) return;
                else if (abi=="__cxa_end_catch") {
                    arm->end=ip;
                    checks.push_back({lo,hi,ip});
                } else {
                    // Only cross a protected call on its normal-return
                    // path. The exceptional successor belongs to this
                    // code fragment's LSDA, not to the hot entry.
                    const auto next=covering_pad(pads,ip,pc);
                    if (!next) return;
                    checks.push_back({lo,hi,ip});
                    checks.push_back({lo,hi,next->entry});
                    if (start && abi=="__cxa_rethrow") {
                        arm->rethrow=ip;
                        arm->cleanup=next->entry;
                        return;
                    }
                    if (arm->count==arm->calls.size() || !abi.empty()) return;
                    arm->calls[arm->count++]={ip,next->entry};
                }
                continue;
            }
            if (arm) {
                // A guard can rethrow before a second decision selects
                // between callbacks. Limit each selector to four leaves,
                // all charged to the same instruction budget.
                if (depth<2 && !arm->end && left && pc<hi &&
                    ((m==ZYDIS_MNEMONIC_TEST && a.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                      b.type==ZYDIS_OPERAND_TYPE_REGISTER && a.reg.value==b.reg.value) ||
                     (m==ZYDIS_MNEMONIC_CMP && b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE))) {
                    --left;
                    ZydisDecodedInstruction branch;
                    if (!intel_decoder().read(im.at(pc,true),branch,nullptr) || branch.length>=hi-pc ||
                        !branch.raw.imm[0].is_relative) return;
                    const auto condition=branch.mnemonic;
                    switch (condition) {
                    case ZYDIS_MNEMONIC_JZ: case ZYDIS_MNEMONIC_JNZ:
                    case ZYDIS_MNEMONIC_JS: case ZYDIS_MNEMONIC_JNS: break;
                    case ZYDIS_MNEMONIC_JL: case ZYDIS_MNEMONIC_JNL:
                    case ZYDIS_MNEMONIC_JLE: case ZYDIS_MNEMONIC_JNLE:
                    case ZYDIS_MNEMONIC_JB: case ZYDIS_MNEMONIC_JNB:
                    case ZYDIS_MNEMONIC_JBE: case ZYDIS_MNEMONIC_JNBE:
                        if (m==ZYDIS_MNEMONIC_CMP) break;
                        return;
                    default: return;
                    }
                    const auto next=pc+branch.length;
                    const auto dest=std::int64_t(next)+branch.raw.imm[0].value.s;
                    if (dest<lo || dest>=hi || dest==next) return;
                    const auto taken=static_cast<std::uint32_t>(dest);
                    for (auto anchor:{ip,pc,taken,next}) checks.push_back({lo,hi,anchor});
                    arm->branch=std::make_unique<Branch>(Branch{ip,pc,taken,next,condition});
                    auto &choice=*arm->branch;
                    if (a.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                        const bool test=m==ZYDIS_MNEMONIC_TEST;
                        const auto reg=std::string(ZydisRegisterGetString(a.reg.value));
                        if ((condition==ZYDIS_MNEMONIC_JZ || condition==ZYDIS_MNEMONIC_JNZ) &&
                            (test || b.imm.value.u<=INT32_MAX))
                            choice.predicate=reg+(condition==ZYDIS_MNEMONIC_JZ ? " == " : " != ")+
                                (test ? "0" : "0x"+hex_rva(static_cast<std::uint32_t>(b.imm.value.u)));
                        else if (test) choice.predicate=reg+(condition==ZYDIS_MNEMONIC_JS ? " < 0" : " >= 0");
                        else if (a.size>=32 && b.imm.value.u<=INT32_MAX) {
                            const auto op=condition==ZYDIS_MNEMONIC_JL ? " < " : condition==ZYDIS_MNEMONIC_JNL ? " >= " :
                                          condition==ZYDIS_MNEMONIC_JLE ? " <= " : condition==ZYDIS_MNEMONIC_JNLE ? " > " : nullptr;
                            if (op) choice.predicate=reg+op+"0x"+hex_rva(static_cast<std::uint32_t>(b.imm.value.u));
                        }
                    }
                    trace(pad,selector,pads,cold,false,nullptr,taken,&choice.yes,depth+1);
                    trace(pad,selector,pads,cold,false,nullptr,next,&choice.no,depth+1);
                    return;
                }
                // The selector is consumed. Follow the normal path through
                // argument conversion and return-value arithmetic.
                const bool move=m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVSD || m==ZYDIS_MNEMONIC_MOVSS;
                if (move && ins.operand_count_visible==2 && a.type==ZYDIS_OPERAND_TYPE_MEMORY) continue;
                if (!ins.operand_count_visible || a.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                    ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,a.reg.value)==ZYDIS_REGISTER_RSP) return;
                if (move && ins.operand_count_visible==2) continue;
                switch (m) {
                case ZYDIS_MNEMONIC_LEA: case ZYDIS_MNEMONIC_MOVSX: case ZYDIS_MNEMONIC_MOVSXD:
                case ZYDIS_MNEMONIC_MOVZX: case ZYDIS_MNEMONIC_CVTTSD2SI: case ZYDIS_MNEMONIC_CVTTSS2SI:
                case ZYDIS_MNEMONIC_CVTSD2SI: case ZYDIS_MNEMONIC_CVTSS2SI: case ZYDIS_MNEMONIC_MOVD:
                case ZYDIS_MNEMONIC_MOVQ: case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB:
                case ZYDIS_MNEMONIC_INC: case ZYDIS_MNEMONIC_DEC: case ZYDIS_MNEMONIC_IMUL:
                case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR:
                case ZYDIS_MNEMONIC_NEG: case ZYDIS_MNEMONIC_NOT: case ZYDIS_MNEMONIC_SHR:
                case ZYDIS_MNEMONIC_SAR: case ZYDIS_MNEMONIC_SHL:
                    continue;
                default: return;
                }
            }
            if (m==ZYDIS_MNEMONIC_MOV && a.type==ZYDIS_OPERAND_TYPE_REGISTER && a.reg.value==ZYDIS_REGISTER_RCX &&
                (saved ? saved->source(b,ins.address_width)==Saved::Object :
                         b.type==ZYDIS_OPERAND_TYPE_REGISTER && b.reg.value==ZYDIS_REGISTER_RAX)) {
                if (!prefix.empty() && argument) return;
                argument=true;
                continue;
            }
            const bool filter=saved ? saved->filter(a,ins.address_width,argument) :
                a.type==ZYDIS_OPERAND_TYPE_REGISTER && (a.reg.value==ZYDIS_REGISTER_RDX || a.reg.value==ZYDIS_REGISTER_EDX);
            if (!modified && filter && (a.type==ZYDIS_OPERAND_TYPE_REGISTER || m==ZYDIS_MNEMONIC_CMP)) {
                if (m==ZYDIS_MNEMONIC_DEC) {
                    compared=1;
                    modified=decrement=true;
                    continue;
                }
                if ((m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_SUB) &&
                    b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && b.imm.value.u<=INT32_MAX) {
                    compared=static_cast<unsigned>(b.imm.value.u);
                    modified=m==ZYDIS_MNEMONIC_SUB;
                    continue;
                }
            }
            if (!compared || !direct) return;
            if (decrement && m!=ZYDIS_MNEMONIC_JZ && m!=ZYDIS_MNEMONIC_JNZ) return;
            bool taken;
            switch (m) {
            case ZYDIS_MNEMONIC_JZ: taken=selector==*compared; break;
            case ZYDIS_MNEMONIC_JNZ: taken=selector!=*compared; break;
            case ZYDIS_MNEMONIC_JL: case ZYDIS_MNEMONIC_JB: taken=selector<*compared; break;
            case ZYDIS_MNEMONIC_JLE: case ZYDIS_MNEMONIC_JBE: taken=selector<=*compared; break;
            case ZYDIS_MNEMONIC_JNL: case ZYDIS_MNEMONIC_JNB: taken=selector>=*compared; break;
            case ZYDIS_MNEMONIC_JNLE: case ZYDIS_MNEMONIC_JNBE: taken=selector>*compared; break;
            default: return;
            }
            if (taken) {
                if (!target_ok(*direct)) return;
                pc=*direct;
            }
        }
    }

    void describe() {
        if (checks.empty()) return;
        std::vector<std::uint32_t> interior;
        try { check_scope_pcs(im,checks,&interior); }
        catch (const InvalidMetadata &) { return; }
        std::sort(interior.begin(),interior.end());
        ExceptionPaths::Path *conditional=nullptr;
        for (const auto &r:routes) {
            const auto bad=[&](auto pc){return std::binary_search(interior.begin(),interior.end(),pc);};
            if (bad(r.begin) || std::any_of(r.prefix.begin(),r.prefix.end(),[&](const auto &step){
                return bad(step.save) || bad(step.call) || bad(step.reload);
            })) continue;
            if (!r.condition.empty() && (bad(r.pad->entry) || std::any_of(r.guards.begin(),r.guards.end(),bad))) continue;
            auto &s=r.pad->detail;
            if (conditional && conditional!=r.pad) { conditional->detail+="]"; conditional=nullptr; }
            if (!conditional && !r.condition.empty()) {
                conditional=r.pad;
                s+="; "+r.condition+" [";
            } else s+="; ";
            s+=r.selector ? "selector "+std::to_string(r.selector) : "cleanup path";
            for (const auto &step:r.prefix) s+=" -> end_catch "+at(step.call);
            if (!r.selector) { s+=" -> resume unwind "+at(r.begin); continue; }
            s+=" -> begin_catch "+at(r.begin);
            const auto valid=[&](const Arm &a) {
                for (unsigned i=0;i<a.count;++i) if (bad(a.calls[i].ip) || bad(a.calls[i].exception)) return false;
                for (unsigned i=0;i<a.jumps;++i) if (bad(a.hops[i])) return false;
                return true;
            };
            const auto calls=[&](const Arm &a,bool first=false) {
                for (unsigned i=0;i<a.count;) {
                    const auto &call=a.calls[i++];
                    s+=(first ? "if " : "; if ")+at(call.ip);
                    first=false;
                    while (i<a.count && a.calls[i].exception==call.exception) s+=" or "+at(a.calls[i++].ip);
                    s+=" throws -> landing pad "+at(call.exception);
                }
            };
            const auto ending=[&](const Arm &a,bool first=false) {
                if (a.rethrow) s+=(a.count ? "; on return rethrow " : "rethrow ")+at(a.rethrow)+
                                 " -> landing pad "+at(a.cleanup);
                else if (a.end && !bad(a.end)) {
                    s+=(a.count ? "; on return end_catch " : first ? "end_catch " : "; end_catch ")+at(a.end);
                    if (a.jump && !bad(a.jump)) s+=" -> "+at(a.jump);
                }
            };
            if (!valid(r.body)) continue;
            calls(r.body);
            if (!r.body.branch) { ending(r.body); continue; }
            const auto complete=[&](auto &&self,const Arm &a)->bool {
                if (!valid(a)) return false;
                if (a.branch) {
                    const auto &b=*a.branch;
                    return !bad(b.test) && !bad(b.ip) && !bad(b.taken) && !bad(b.next) &&
                           self(self,b.yes) && self(self,b.no);
                }
                if (a.rethrow) return !bad(a.rethrow) && !bad(a.cleanup);
                return a.end && a.jump && !bad(a.end) && !bad(a.jump);
            };
            if (!complete(complete,r.body)) continue;
            const auto decision=[&](auto &&self,const Branch &b)->void {
                const bool shared=b.yes.end && b.yes.end==b.no.end && b.yes.jump==b.no.jump;
                const auto outcome=[&](const Arm &a,std::uint32_t first) {
                    if (shared && !a.count) { s+=" "+at(first); return; }
                    const auto event=a.count ? a.calls.front().ip : a.branch ? a.branch->test : a.rethrow ? a.rethrow : a.end;
                    if (event!=first) s+=" "+at(first);
                    s+=" [";
                    calls(a,true);
                    if (a.branch) {
                        if (a.count) s+="; on return ";
                        self(self,*a.branch);
                    } else if (!shared) ending(a,true);
                    s+="]";
                };
                s+=std::string(ZydisMnemonicGetString(b.condition))+" at "+at(b.ip);
                if (!b.predicate.empty()) s+=" ("+b.predicate+")";
                s+=" taken";
                outcome(b.yes,b.taken);
                s+=", fallthrough";
                outcome(b.no,b.next);
                if (shared) s+="; shared end_catch "+at(b.yes.end)+" -> "+at(b.yes.jump);
            };
            s+="; ";
            decision(decision,*r.body.branch);
        }
        if (conditional) conditional->detail+="]";
    }
};

ExceptionPaths lsda(const Image &im,const Image::RuntimePiece &fn,bool named,bool peer=false,
                    bool roots_only=false,bool c_cleanup=false) {
    auto f=data(im,fn.handler_data);
    require(f.word(1)==0xff); // LPStart omitted: offsets use the current runtime entry.
    const auto types=f.word(1);
    // libgcc's C personality shares the call-site table, but only
    // dispatches cleanups. Never attribute a C++ selector to it.
    if (c_cleanup) require(types==0xff);
    std::uint32_t types_end=0;
    unsigned type_width=0;
    if (types!=0xff) {
        const auto length=f.uleb();
        types_end=sum(f.pos,length);
        require(length<=f.bytes.size());
        switch (types&15) {
        case 0: case 4: case 12: type_width=8; break;
        case 2: case 10: type_width=2; break;
        case 3: case 11: type_width=4; break;
        default: throw InvalidMetadata{};
        }
    }
    require(f.word(1)==1);
    const auto length=f.uleb(),action_table=sum(f.pos,length);
    require(length<=f.bytes.size() && (!types_end || action_table<=types_end));
    f.bytes=f.bytes.first(length);
    ExceptionPaths out{named ? "GCC LSDA" : "GCC LSDA layout; personality unverified"};
    struct Actions { std::vector<unsigned> selectors; bool cleanup=false,all=false; };
    std::vector<Actions> actions;
    bool typed_catch=false;
    std::uint32_t previous_end=fn.entry;
    Budget budget;
    while (!f.bytes.empty()) {
        budget.take(1);
        const auto lo=sum(fn.entry,f.uleb()),hi=sum(lo,f.uleb()),pad=f.uleb(),action=f.uleb();
        require(lo>=previous_end && hi<=fn.entry_end);
        previous_end=hi;
        if (!pad) { require(!action); continue; }
        const auto dest=sum(fn.entry,pad);
        require(hi>lo && dest<fn.entry_end);
        target(im,dest);
        if (!roots_only) actions.emplace_back().cleanup=!action;
        std::string detail;
        if (action) {
            auto addr=sum(action_table,action-1);
            std::array<std::uint32_t,64> seen{};
            for (unsigned i=0;;++i) {
                budget.take(1);
                require(i<seen.size() && addr>=action_table && addr<types_end &&
                        std::find(seen.begin(),seen.begin()+i,addr)==seen.begin()+i);
                seen[i]=addr;
                auto a=data(im,addr);
                a.bytes=a.bytes.first(std::min<std::size_t>(a.bytes.size(),types_end-addr));
                const auto filter=a.leb(true);
                const auto displacement_at=a.pos;
                const auto next=a.leb(true);
                if (!detail.empty()) detail+=", ";
                if (!filter) {
                    if (!roots_only) {
                        detail+="cleanup";
                        actions.back().cleanup=true;
                    }
                } else {
                    require(filter>0 && type_width && std::uint64_t(filter)*type_width<=types_end-a.pos);
                    auto slot=data(im,types_end-static_cast<unsigned>(filter)*type_width);
                    require(slot.bytes.size()>=type_width);
                    typed_catch=true;
                    if (!roots_only) {
                        actions.back().selectors.push_back(static_cast<unsigned>(filter));
                        const auto span=slot.bytes.first(type_width);
                        if (std::all_of(span.begin(),span.end(),[](auto b){return b==0;})) {
                            detail+="catch (...)";
                            actions.back().all=true;
                        } else {
                            detail+="catch type#"+std::to_string(filter);
                            const auto type=gnu_type(im,slot,types);
                            if (!type.empty()) detail+=" ("+type+")";
                        }
                    }
                }
                if (!next) break;
                const auto to=std::int64_t(displacement_at)+next;
                require(to>=action_table && to<types_end);
                addr=static_cast<std::uint32_t>(to);
            }
        } else if (!roots_only) detail="cleanup";
        if (!roots_only) detail+="; for "+at(lo)+".."+at(hi);
        out.paths.push_back({dest,"landing pad",std::move(detail),lo,hi});
    }
    require(named || peer || typed_catch);
    out.gnu_roots=named || peer || typed_catch;
    out.cleanup_only=out.gnu_roots && !typed_catch;
    if (!roots_only) {
        HandlerExits exits{im,16384,&out.paths};
        GnuRoutes routes{im,fn};
        unsigned split_budget=8;
        for (std::size_t i=0;i<out.paths.size();++i) {
            auto &p=out.paths[i];
            const auto &action=actions[i];
            exits.cleanup=named && action.selectors.empty();
            const auto dispatch=[&](const auto &pads,const Image::RuntimePiece *cold) {
                if (!named) return;
                const auto saved=routes.saves(p.entry,cold);
                if (!saved && action.selectors.empty()) return;
                const auto trace=[&](unsigned selector) {
                    routes.trace(p,selector,pads,cold,action.cleanup,saved ? &*saved : nullptr);
                };
                for (auto selector:action.selectors) trace(selector);
                if (action.cleanup && !action.all) trace(0);
            };
            const auto jump=landing_jump(im,p.entry,fn.entry_end);
            if (jump) p.detail+="; jumps "+at(*jump);
            exits.describe(p,false);
            // GCC can split the landing code into a separate cold section
            // with its own LSDA. Only follow a direct transfer to its exact
            // runtime entry. The rethrow belongs to that row's PC map.
            if (!jump || (*jump>=fn.entry && *jump<fn.entry_end)) {
                dispatch(out.paths,nullptr);
                continue;
            }
            if (!split_budget || !exits.left) continue;
            const auto part=im.runtime_piece(*jump);
            if (!part || part->entry!=*jump || !part->handler_data || part->handler!=fn.handler) continue;
            --split_budget;
            try {
                const auto cold=lsda(im,*part,named,peer || typed_catch,true,c_cleanup);
                ExceptionPaths::Path fragment{*jump,"landing pad",{}};
                HandlerExits split{im,exits.left,&cold.paths,exits.cleanup};
                split.describe(fragment,false);
                exits.left=split.left;
                p.detail+=fragment.detail;
                p.exits_incomplete|=fragment.exits_incomplete;
                dispatch(cold.paths,&*part);
            } catch (const InvalidMetadata &) {
                // Keep the explicit jump but do not infer an exception exit.
            }
        }
        routes.describe();
    }
    return out;
}
// Look for typed witnesses on either side in increasing row distance.
// The layout hints exclude non-candidates. The full owner and record
// validation below still runs independently for each proposed witness.
template<class Check>
bool typed_neighbor(const Image &im,const Image::RuntimePiece &owner,Image::UnwindPeers::Shape kind,
                    Check &&verify) {
    using Index=Image::UnwindPeers;
    const RuntimeTable table(im);
    const auto pos=table.after(owner.entry);
    if (!pos) return false;
    const auto index=pos-1;
    std::call_once(im.unwind_peers_once,[&]{im.unwind_peers=std::make_shared<Index>();});
    auto &cache=*im.unwind_peers;
    std::shared_ptr<const Index::Page> below,above;
    unsigned left=8;
    const auto consider=[&](std::size_t i,std::shared_ptr<const Index::Page> &page) {
        const auto first=i-i%Index::rows;
        if (!page || page->first!=first) page=cache.get(im,table,first);
        const auto offset=i-first;
        if (page->handlers[offset]!=owner.handler || !(page->shapes[offset]&kind)) return false;
        const auto peer=table.metadata_at(i).handler;
        if (!peer || peer->handler!=owner.handler || peer->handler_data==owner.handler_data ||
            (peer->entry<owner.entry_end && owner.entry<peer->entry_end)) return false;
        try {
            return verify(*peer);
        } catch (const InvalidMetadata &) {
            --left;
            return false;
        }
    };
    // Bound even a cold miss on a multi-GiB PE to neighboring pages.
    const auto count=table.count();
    const auto radius=kind==Index::Gnu ? 256u : 2048u;
    for (std::size_t d=1;left && d<=radius;++d) {
        if (index>=d && consider(index-d,below)) return true;
        if (left && index+d<count && consider(index+d,above)) return true;
        if (index<d && index+d>=count) break;
    }
    // Static runtime objects commonly live far from their clients.
    // Use one more bounded window around the handler itself. Share the
    // original validation allowance and never re-check overlapping rows.
    if (!left || kind==Index::Gnu) return false;
    const auto pivot=table.after(owner.handler);
    for (auto i=pivot>256 ? pivot-256 : 0;left && i<std::min(count,pivot+256);++i) {
        if (i+radius>=index && i<=index+radius) continue;
        if (consider(i,above)) return true;
    }
    return false;
}

bool same_gnu_layout(const Image &im,const Image::RuntimePiece &fn) {
    return typed_neighbor(im,fn,Image::UnwindPeers::Gnu,[&](const Image::RuntimePiece &peer) {
        // An actual typed action, protected range and executable landing
        // pad must all validate for a separate owner of the same routine.
        lsda(im,peer,false,false,true);
        return true;
    });
}

// A private handler has no import name. Corroborate the encoding with a
// separate, non-overlapping owner using precisely the same routine. The
// pair needs an independently verified typed record or filter. Check the
// relation in both directions without using prior query results.
bool same_msvc_layout(const Image &im,const Image::RuntimePiece &fn,bool scopes,std::uint32_t info) {
    if (!fn.win64_unwind || fn.begin!=fn.entry || fn.end!=fn.entry_end) return false;
    using Index=Image::UnwindPeers;
    const auto kind=scopes ? Index::Seh : Index::Fh4;
    const auto proxy=personality(im,fn.handler);
    if (proxy.forwarded && proxy.scopes!=scopes) return false;
    const auto gate_allows=[&](const Image::RuntimePiece &peer) {
        return !proxy.gate || peer.handler!=fn.handler ||
               owner_language(im,peer,proxy)!=Language::Other;
    };
    const auto verify=[&](const Image::RuntimePiece &peer) {
        if (!gate_allows(peer)) return false;
        auto header=data(im,peer.handler_data);
        if (scopes) {
            seh(im,peer,header,Language::Unknown);
        } else {
            const auto other=header.word();
            if (other==info || !im.readonly_section(other,4) ||
                fh3_magic(data(im,other).word())) return false;
            Fh4Context witness;
            fh4(im,peer,other,false,true,witness);
        }
        return true;
    };
    if (typed_neighbor(im,fn,kind,verify)) return true;
    if (proxy.forwarded && proxy.forwarded!=fn.handler) {
        // Only the handler key changes. The original owner's interval,
        // handler data and validation work remain independent.
        auto direct=fn;
        direct.handler=proxy.forwarded;
        if (typed_neighbor(im,direct,kind,verify)) return true;
    }
    // The only typed record may be this very owner. Validate it with
    // no peer privileges before considering a single scope or cleanup.
    try {
        if (scopes) {
            seh(im,fn,data(im,fn.handler_data),Language::Unknown);
        } else {
            if ((data(im,info).word(1)&0x93)!=0x10) return false;
            Fh4Context witness;
            fh4(im,fn,info,false,true,witness);
        }
    } catch (const InvalidMetadata &) { return false; }
    return typed_neighbor(im,fn,scopes ? Index::SingleScope : Index::UnwindOnly,
        [&](const Image::RuntimePiece &peer) {
            if (!gate_allows(peer)) return false;
            auto header=data(im,peer.handler_data);
            if (scopes) {
                seh(im,peer,header,Language::Unknown,true);
            } else {
                const auto other=header.word();
                if (other==info || !im.readonly_section(other,4)) return false;
                Fh4Context cleanup;
                cleanup.peer=true;
                require(fh4(im,peer,other,false,true,cleanup).cleanup_only);
            }
            return true;
        });
}
enum class PathMode { Roots, Summary, Details };
ExceptionPaths read_paths(const Image &im,const Image::RuntimePiece &fn,Language lang,bool known_gnu,PathMode mode) {
    const bool roots_only=mode==PathMode::Roots;
    // GNU auxiliary decoding adds descriptions. MSVC catch analysis can
    // discover actual continuations, so retain it even for body queries.
    const bool brief=mode!=PathMode::Details;
    try {
        require(lang!=Language::Other);
        auto header=data(im,fn.handler_data);
        if (lang==Language::Seh || lang==Language::GsSeh) return seh(im,fn,header,lang);
        if (lang==Language::Gnu || lang==Language::GnuC)
            return lsda(im,fn,true,false,brief,lang==Language::GnuC);
        if (lang==Language::Unknown && header.bytes.size()>=4 && header.bytes.front()==0xff) {
            // The full scan already defers cleanups until a typed record
            // verifies this personality. No need for a local .pdata search.
            try {
                return lsda(im,fn,false,known_gnu || (!roots_only && header.bytes[1]==0xff && same_gnu_layout(im,fn)),brief);
            }
            catch (const InvalidMetadata &) {} // A private FH4 data RVA can also end in 0xff.
        }
        const auto info=header.word();
        if (lang==Language::Unknown && info && info<=8192 && !im.readonly_section(info,1))
            return seh(im,fn,data(im,fn.handler_data),lang,same_msvc_layout(im,fn,true,info));
        if (lang==Language::Fh3 || (lang==Language::Unknown && fh3_magic(data(im,info).word())))
            return fh3(im,fn,info,lang==Language::Fh3,roots_only);
        Fh4Context context;
        if (lang==Language::Unknown) {
            const auto flags=data(im,info).word(1);
            require(!(flags&0x82) && (flags&0x18));
            context.peer=same_msvc_layout(im,fn,false,info);
        }
        return fh4(im,fn,info,lang==Language::Fh4,roots_only,context,0,mode==PathMode::Details);
    } catch (const InvalidMetadata &) {
        if (roots_only) return {};
        return {"exception handler "+at(fn.handler)+"; handler records unresolved"};
    }
}
} // namespace

ExceptionRootScan::Language ExceptionRootScan::identify(const Image::RuntimePiece &fn) {
    const auto it=std::find_if(handlers.begin(),handlers.end(),[&](auto p){return p.first==fn.handler;});
    Personality identity;
    if (it!=handlers.end()) identity=it->second;
    else {
        identity=image.at(fn.handler,true).empty() ? Language::Other : personality(image,fn.handler);
        handlers[next]={fn.handler,identity};
        next=(next+1)%handlers.size();
    }
    return owner_language(image,fn,identity);
}
ExceptionPaths ExceptionRootScan::describe(const Image::RuntimePiece &fn,bool details) {
    if (!fn.handler || !fn.handler_data || image.at(fn.handler,true).empty())
        return {"no language handler in PE unwind metadata"};
    const auto language=identify(fn);
    auto out=read_paths(image,fn,language,false,details ? PathMode::Details : PathMode::Summary);
    if (details || !out.gnu_roots || (language!=Language::Gnu && language!=Language::GnuC) ||
        fn.entry!=fn.begin || fn.end!=fn.entry_end || fn.end<=fn.begin ||
        !image.fixed_stack_allocation(fn.end-1)) return out;
    // A hot LSDA can legitimately contain zero landing pads: the
    // throwing calls and their catch then live in a cold runtime row.
    // Reachability is established by the ordinary decoder. The frame
    // check below deliberately does not call describe() recursively.
    collect_split_landing_pads(image,{fn.begin,fn.end},out);
    return out;
}
ExceptionPaths ExceptionRootScan::gnu_cleanup(const Image::RuntimePiece &fn) {
    if (!fn.handler || !fn.handler_data) return {};
    const auto lang=identify(fn);
    if (lang!=Language::Gnu && lang!=Language::GnuC) return {};
    auto paths=read_paths(image,fn,lang,false,PathMode::Roots);
    if (!paths.cleanup_only) return {};
    return paths;
}
ExceptionPaths ExceptionRootScan::get(const Image::RuntimePiece &fn,bool known_gnu) {
    if (!fn.handler || !fn.handler_data) return {};
    const auto lang=identify(fn);
    if (lang==Language::Other) return {};
    if (lang==Language::Unknown) {
        // Avoid a peer scan for arbitrary language data. Private FH3
        // remains descriptive; a corroborated FH4/SEH record must still
        // validate every individual entry before it can supply roots.
        const auto header=image.at(fn.handler_data);
        if (header.size()<4) return {};
        if (header[0]==0xff && !known_gnu && header[1]==0xff) return {};
        if (header[0]!=0xff) {
            const auto info=Reader{header,fn.handler_data}.word();
            if (!info) return {};
            if (info>8192 || image.readonly_section(info,1)) {
                const auto raw=image.at(info);
                if (raw.size()<4 || !(raw[0]&0x18) || (raw[0]&0x82) ||
                    fh3_magic(Reader{raw,info}.word())) return {};
            }
        }
    }
    return read_paths(image,fn,lang,known_gnu,PathMode::Roots);
}

// With no saved nonvolatiles, a matching frame size alone is weak
// evidence. Require an actual protected CALL and a separate, direct
// landing jump to the start of the inherited runtime row. Never
// follow a tail jump from an ordinary block on this evidence alone.
bool inherited_landing(const Image &image,const Image::RuntimePiece &hot,const Image::RuntimePiece &cold) {
    ExceptionRootScan scan(image);
    const auto paths=scan.get(hot,false);
    if (paths.format!="GCC LSDA" || paths.paths.empty() || scan.get(cold,false).format!="GCC LSDA")
        return false;
    const auto &decoder=intel_decoder();
    for (const auto &p:paths.paths) {
        ZydisDecodedInstruction call,jump;
        if (p.entry<hot.begin || p.entry>=hot.end || p.begin>=p.end ||
            !decoder.read(image.at(p.entry,true),jump,nullptr) || jump.length>hot.end-p.entry ||
            jump.mnemonic!=ZYDIS_MNEMONIC_JMP || !jump.raw.imm[0].is_relative ||
            std::int64_t(p.entry)+jump.length+jump.raw.imm[0].value.s!=cold.begin ||
            !decoder.read(image.at(p.begin,true),call,nullptr) || call.length>p.end-p.begin ||
            call.meta.category!=ZYDIS_CATEGORY_CALL || call.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
            (p.entry<p.begin+call.length && p.begin<p.entry+jump.length)) continue;
        if (image.loader_unchanged(p.entry,jump.length) && image.loader_unchanged(p.begin,call.length))
            return true;
    }
    return false;
}

bool FunctionRegions::linked_mingw_frame(Span other) {
    if (image.symbols || !bounded || initial.second<=initial.first || other.second<=other.first) return false;
    const auto hot=image.runtime_piece(initial.first);
    const auto cold=image.runtime_piece(other.first);
    if (!hot || !cold || hot->entry!=initial.first || hot->entry_end!=initial.second ||
        cold->entry!=other.first || cold->entry_end!=other.second || hot->handler!=cold->handler ||
        !hot->handler_data || !cold->handler_data || hot->handler_data==cold->handler_data) return false;
    const auto a=image.at(hot->handler_data),b=image.at(cold->handler_data);
    if (a.empty() || b.empty() || a[0]!=0xff || b[0]!=0xff ||
        !image.matches_cold_frame(hot->end-1,*cold)) return false;
    // Both LSDAs need an identified MinGW personality. Matching stack
    // depth or a plausible displacement into another function is weak.
    ExceptionRootScan scan(image);
    return scan.get(*hot,false).format=="GCC LSDA" && scan.get(*cold,false).format=="GCC LSDA";
}

std::optional<std::pair<std::uint32_t,std::uint32_t>>
primary_mingw_frame(const Image &image,const Image::RuntimePiece &cold) {
    if (image.symbols || !cold.handler_data || !cold.handler || !cold.win64_unwind) return {};
    const auto candidates=image.split_frames(cold);
    if (candidates.empty()) return {};
    ExceptionRootScan scan(image);
    if (scan.get(cold,false).format!="GCC LSDA") return {};
    std::optional<FunctionRegions::Span> owner;
    // Bound the sum of decoded owner listings. Never let the order of
    // sibling rows select one of two possible parents.
    std::size_t left=32768;
    for (const auto &hot:candidates) {
        if (hot.handler_data==cold.handler_data) continue;
        const auto paths=scan.get(hot,false);
        if (paths.format!="GCC LSDA") continue;
        if (!left) return {};
        const auto listing=peer_listing(image,{hot.begin,hot.end},&paths);
        if (listing.ops.size()>=left || listing.overlapping || listing.resume || listing.switch_limited) return {};
        left-=listing.ops.size()+1;
        const auto dest=std::ranges::lower_bound(listing.ops,cold.begin,{},&FlowInstruction::ip);
        if (dest==listing.ops.end() || dest->ip>=cold.end) continue;
        if (owner) return {};
        owner=FunctionRegions::Span{hot.begin,hot.end};
    }
    return owner;
}

std::vector<std::uint32_t> ExceptionRootScan::split_entries(const Image::RuntimePiece &cold) {
    std::vector<std::uint32_t> entries;
    const auto collect=[&](const Image::RuntimePiece &owner,const ExceptionPaths &paths) {
        const auto code=peer_listing(image,{owner.begin,owner.end},&paths);
        if (code.overlapping || code.resume || code.switch_limited) return;
        for (const auto &[ip,table]:code.switches) {
            if (table.possible() || table.prefix || table.roots_only || ip<owner.begin || ip>=owner.end) continue;
            table.each_transfer([&](std::uint32_t dest,unsigned) {
                if (dest>cold.begin && dest<cold.end) entries.push_back(dest);
            });
        }
        for (const auto &op:code.ops) {
            if ((op.flow!=Flow::Jump && op.flow!=Flow::Conditional) ||
                op.target<=cold.begin || op.target>=cold.end ||
                op.ip<owner.begin || op.ip>=owner.end) continue;
            const auto raw=image.at(op.ip,true);
            ZydisDecodedInstruction branch;
            if (intel_decoder().read(raw,branch,nullptr) && branch.length==op.length &&
                branch.raw.imm[0].is_relative && branch.mnemonic!=ZYDIS_MNEMONIC_XBEGIN &&
                std::int64_t(op.ip)+branch.length+branch.raw.imm[0].value.s==op.target)
                entries.push_back(op.target);
        }
    };
    if (image.is_elf()) {
        // A split ELF range can start with a terminal pad. Require a
        // unique matching CFI/rejoin or terminal proof first, then take
        // only the edges actually reached from the other FDE.
        const auto parent=primary_elf_frame(image,cold.begin,cold.end);
        if (!parent) return {};
        const auto owner=image.runtime_piece(parent->first);
        if (!owner || owner->begin!=parent->first || owner->end!=parent->second) return {};
        const auto paths=elf_body_paths(image,owner->begin,owner->end);
        if (paths.format=="ELF LSDA") collect(*owner,paths);
    } else {
        const auto lang=identify(cold);
        if (lang!=Language::Gnu && lang!=Language::GnuC) return entries;
        unsigned left=2048,walks=8;
        // A raw displacement is a cheap reason to inspect a possible
        // sibling. Only edges reached in its actual listing count.
        const auto possible_edge=[&](const Image::RuntimePiece &owner) {
            auto bytes=image.at(owner.begin,true);
            bytes=bytes.first(std::min<std::size_t>(owner.end-owner.begin,bytes.size()));
            for (unsigned i=0;i+2<=bytes.size();++i) {
                if (bytes[i]==0xeb || (bytes[i]&0xf0)==0x70) {
                    const auto to=std::int64_t(owner.begin)+i+2+std::bit_cast<std::int8_t>(bytes[i+1]);
                    if (to>=cold.begin && to<cold.end) return true;
                }
                if (i+5>bytes.size() || (bytes[i]!=0xe9 && !(i && bytes[i-1]==0x0f && (bytes[i]&0xf0)==0x80))) continue;
                std::int32_t delta;
                std::memcpy(&delta,bytes.data()+i+1,4);
                const auto to=std::int64_t(owner.begin)+i+5+delta;
                if (to>=cold.begin && to<cold.end) return true;
            }
            return false;
        };
        for (const auto &owner:image.split_frames(cold)) {
            const auto paths=read_paths(image,owner,lang,false,PathMode::Roots);
            if (!paths.gnu_roots) continue;
            bool linked=false;
            for (const auto &p:paths.paths) {
                if (!left--) return {};
                const auto jump=landing_jump(image,p.entry,owner.end);
                if (!jump || *jump<cold.begin || *jump>=cold.end) continue;
                linked=true;
                if (*jump>cold.begin) entries.push_back(*jump);
            }
            // A normal branch or a switch can share the cold record
            // with cleanups. Never infer fallthrough past a noreturn call.
            if (!walks || owner.end-owner.begin>65536 || (!linked && !possible_edge(owner))) continue;
            --walks;
            collect(owner,paths);
        }
    }
    std::sort(entries.begin(),entries.end());
    entries.erase(std::unique(entries.begin(),entries.end()),entries.end());
    return entries;
}
bool ExceptionPaths::Path::protects(std::uint32_t at) const {
    if (begin<=at && at<end) return true;
    const auto after=std::upper_bound(ranges.begin(),ranges.end(),at,
        [](auto ip,const auto &span){return ip<span.first;});
    return after!=ranges.begin() && at<(after-1)->second;
}

bool ExceptionPaths::Path::resumes_at(std::uint32_t at) const {
    return at && std::find(continuations.begin(),continuations.end(),at)!=continuations.end();
}

std::string ExceptionPaths::Path::text(bool inline_nested) const {
    auto result=kind+(detail.empty() ? "" : " "+detail);
    if (!inline_nested) return result;
    for (std::size_t i=0;i<nested.size();++i) {
        if (i==ExceptionMetadataBudget::fh4_inline) {result+="; more at "+at(entry);break;}
        const auto &child=nested[i];
        result+="; nested "+child.kind+" "+at(child.entry);
        const auto description=child.text(true);
        const auto prefix=child.kind.size()+1;
        if (prefix<description.size() && description.size()-prefix<=ExceptionMetadataBudget::fh4_inline_bytes)
            result+=" {"+description.substr(prefix)+"}";
    }
    if (!nested.empty() && nested_parent_unverified) result+=" (parent FH4 personality unverified)";
    return result;
}

std::shared_ptr<const CFGExceptionEdges> ExceptionPaths::graph_edges() const {
    if (paths.empty() || !trusted()) return {};
    // Keep ranges instead of an instruction x action matrix. A funclet
    // without a known protected PC is still an independent entry. Treat
    // the zero-length marker as a root only, never as a throw site.
    using Kind=CFGExceptionEdges::Kind;
    auto result=std::make_shared<CFGExceptionEdges>();
    result->precise_calls=gnu_roots && format.find("unverified")==std::string::npos;
    result->edges.reserve(paths.size());
    for (const auto &p:paths) {
        if (!p.entry) continue;
        const auto type=p.kind=="catch" || p.kind=="except" ? Kind::Catch :
            p.kind=="filter" ? Kind::Filter :
            p.kind=="finally" || p.kind=="cleanup" ? Kind::Cleanup : Kind::Landing;
        if (p.begin<p.end) result->edges.push_back({p.begin,p.end,p.entry,type});
        for (const auto &[lo,hi]:p.ranges)
            if (lo<hi) result->edges.push_back({lo,hi,p.entry,type});
        if (!p.mapped()) result->edges.push_back({0,0,p.entry,type});
        for (auto resume:p.continuations) if (resume)
            result->edges.push_back({p.entry,p.entry,resume,Kind::Continuation});
    }
    auto &edges=result->edges;
    std::sort(edges.begin(),edges.end(),[](const auto &a,const auto &b) {
        if (a.target!=b.target) return a.target<b.target;
        if (a.begin!=b.begin) return a.begin<b.begin;
        if (a.end!=b.end) return a.end<b.end;
        return a.kind<b.kind;
    });
    edges.erase(std::unique(edges.begin(),edges.end()),edges.end());
    return result;
}

CFGProtectedCalls::CFGProtectedCalls(const ExceptionPaths &paths,std::span<const FlowInstruction> ops,
                                    bool closed,std::shared_ptr<const CFGExceptionEdges> existing)
    : normal(ops),complete(closed),graph(existing ? std::move(existing) : paths.graph_edges()) {
    if (paths.paths.empty()) return;
    if (!graph || !paths.gnu_roots) { invalid=true; return; }
    const auto &edges=graph->edges;
    const auto offset=[&](const auto *p) { return static_cast<unsigned>(p-edges.data()); };
    sites.reserve(paths.paths.size());
    std::uint32_t prior=0;
    for (const auto &p:paths.paths) {
        if (!p.entry || p.begin<prior || p.begin>=p.end || !p.ranges.empty() || p.pc_incomplete) {
            invalid=true;
            return;
        }
        const auto landing=graph->to(p.entry);
        const auto at=std::ranges::lower_bound(landing,std::pair{p.begin,p.end},{},
            [](const auto &edge) {return std::pair{edge.begin,edge.end};});
        if (at==landing.end() || at->begin!=p.begin || at->end!=p.end) {
            invalid=true;
            return;
        }
        sites.push_back({offset(&*at),offset(landing.data())});
        prior=p.end;
    }
    queued.resize(edges.size());
    active.resize(sites.size());
}

std::uint32_t CFGProtectedCalls::activate(std::uint32_t pc,std::uint64_t after) {
    if (invalid || sites.empty()) return 0;
    const auto it=std::upper_bound(sites.begin(),sites.end(),pc,
        [&](auto key,Source row){return key<graph->edges[row.edge].end;});
    if (it==sites.end()) return 0;
    const auto &edge=graph->edges[it->edge];
    if (after<=edge.begin) return 0;
    if (pc<edge.begin || after>edge.end || after<=pc) {
        // Bad coverage of one call cannot hide a complete record
        // elsewhere, even in a different pad of the same function.
        partial=true;
        return 0;
    }
    active[it-sites.begin()]=true;
    if (queued[it->first]) return 0;
    queued[it->first]=true;
    if (!normal.empty()) roots.push_back(edge.target);
    return edge.target;
}

std::string ExceptionPaths::scope() const {
    auto result=format;
    if (split_incomplete) result+="; partial: nested EH";
    if (unwind_incomplete) result+="; partial: unwind return-address rules";
    if (std::ranges::any_of(paths,&Path::pc_incomplete)) result+="; incomplete protected ranges";
    if (std::ranges::any_of(paths,&Path::exits_incomplete)) result+="; incomplete handler exits";
    return result;
}
NativeAnswer ExceptionPaths::page(unsigned limit,unsigned skip) const {
    NativeAnswer answer;
    answer.scope=scope();
    const auto line=[&](std::uint32_t rva,const auto &description) {
        if (skip) --skip;
        else if (answer.lines.size()==limit) answer.limited=true;
        else answer.lines.push_back({rva,description()});
    };
    for (const auto &p:paths) {
        if (answer.limited) break;
        line(p.entry,[&]{return p.text();});
    }
    const auto children=[&](auto &&visit,const Path &parent,bool uncertain) -> void {
        uncertain|=parent.nested_parent_unverified;
        for (const auto &p:parent.nested) {
            if (answer.limited) break;
            line(p.entry,[&]{return "nested "+p.text()+"; in catch "+at(parent.entry)+
                                    (uncertain ? " (parent FH4 personality unverified)" : "");});
            visit(visit,p,uncertain);
        }
    };
    for (const auto &p:paths) {
        if (answer.limited) break;
        children(children,p,false);
    }
    for (const auto &note:unwind_notes) {
        if (answer.limited) break;
        line(note.entry,[&]{return note.text();});
    }
    return answer;
}
} // namespace dfa::native
