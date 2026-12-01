#include "native_exception.hpp"
#include "native_decode.hpp"
#include "native_function.hpp"
#include <bit>
#include <cstring>

namespace dfa::native {
namespace {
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
enum class Language { Unknown, Other, Gnu, Fh3, Fh4 };
Language language(std::string_view name) {
    if (name=="__gxx_personality_seh0") return Language::Gnu;
    if (name=="__CxxFrameHandler4" || name=="__GSHandlerCheck_EH4") return Language::Fh4;
    if (name=="__CxxFrameHandler3" || name=="__GSHandlerCheck_EH") return Language::Fh3;
    return name.empty() ? Language::Unknown : Language::Other;
}
Language personality(const Image &im,std::uint32_t ip) {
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
    return language(im.export_label(ip));
}
std::string type_name(const Image &im,std::uint32_t type) {
    if (!type) return "(...)";
    auto bytes=im.at(type);
    require(bytes.size()>17 && bytes[16]=='.');
    const auto max=std::min<std::size_t>(bytes.size()-16,256);
    const auto *name=reinterpret_cast<const char *>(bytes.data()+16);
    const auto *end=static_cast<const char *>(std::memchr(name,0,max));
    require(end && end>name+1);
    const std::string_view s(name,static_cast<std::size_t>(end-name));
    if (s==".H") return "int";
    if (s==".I") return "unsigned int";
    if (s.size()>6 && (s.starts_with(".?AV") || s.starts_with(".?AU")) && s.ends_with("@@")) {
        const auto cls=s.substr(4,s.size()-6);
        if (cls.size()<=64 && cls.find_first_not_of("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_")==cls.npos)
            return std::string(cls);
    }
    return "type "+at(type);
}
void target(const Image &im,std::uint32_t ip) { require(ip && !im.at(ip,true).empty()); }
void catch_target(const Image &im,std::uint32_t ip) {
    target(im,ip);
    if (auto fn=im.function_range(ip)) require(fn->first==ip);
}
std::string states(unsigned lo,unsigned hi) {
    return "try state "+std::to_string(lo)+(lo==hi ? "" : ".."+std::to_string(hi));
}

ExceptionPaths fh4(const Image &im,const Image::RuntimePiece &fn,std::uint32_t info,bool named) {
    auto f=data(im,info);
    const auto flags=f.word(1);
    require(!(flags&128));
    if (flags&4) f.compressed();
    const auto uw=flags&8 ? f.word() : 0, tb=flags&16 ? f.word() : 0, ipmap=f.word();
    if (flags&1) f.compressed();
    // FH4 has no format magic. A private personality requires corroborating
    // try, state, target and continuation records before displaying addresses.
    require(named || (tb && ipmap && !(flags&2)));
    bool located_state=false,continuation=false;
    Budget budget;
    if (ipmap && !(flags&2)) {
        auto ip=data(im,ipmap);
        auto address=fn.entry;
        for (auto n=budget.take(ip.compressed());n;--n) {
            address=sum(address,ip.compressed());
            const auto state=ip.compressed();
            require(address<=fn.entry_end && state<=65536);
            located_state|=state!=0;
        }
    }
    ExceptionPaths out{named ? "MSVC FH4" : "FH4 layout; personality unverified"};
    if (tb) {
        auto tries=data(im,tb);
        for (auto n=budget.take(tries.compressed());n;--n) {
            const auto lo=tries.compressed(),hi=tries.compressed(),last=tries.compressed();
            require(lo<=hi && hi<=last && last<65536);
            auto handlers=data(im,tries.word());
            const auto count=budget.take(handlers.compressed());
            require(count!=0);
            for (unsigned j=0;j<count;++j) {
                const auto h=handlers.word(1), continuations=(h>>4)&3u;
                require(!(h&192) && continuations<=2);
                if (h&1) handlers.compressed();
                const auto name=type_name(im,h&2 ? handlers.word() : 0);
                if (h&4) handlers.compressed();
                const auto dest=handlers.word();
                catch_target(im,dest);
                std::string detail=name+"; "+states(lo,hi);
                for (unsigned k=0;k<continuations;++k) {
                    const auto addr=h&8 ? handlers.word() : sum(fn.entry,handlers.compressed());
                    target(im,addr);
                    if (!named) require(addr>=fn.entry && addr<fn.entry_end);
                    continuation=true;
                    detail+=(k ? ", " : "; continues ")+at(addr);
                }
                out.paths.push_back({dest,"catch",std::move(detail)});
            }
        }
    }
    require(named || (located_state && continuation && !out.paths.empty()));
    if (uw) {
        auto entries=data(im,uw);
        for (auto n=budget.take(entries.compressed());n;--n) {
            const auto kind=entries.compressed()&3;
            if (!kind) continue;
            const auto dest=entries.word();
            target(im,dest);
            std::string object;
            if (kind<3) {
                const auto offset=entries.compressed();
                object=std::string(kind==1 ? "object at frame+" : "object pointer at frame+")+"0x"+hex_rva(offset);
            }
            out.paths.push_back({dest,"cleanup",std::move(object)});
        }
    }
    return out;
}

ExceptionPaths fh3(const Image &im,std::uint32_t info) {
    auto f=data(im,info);
    require((f.word()&0x1fffffff)==0x19930522);
    Budget budget;
    const auto states_count=budget.take(f.word()),uw=f.word(),count=budget.take(f.word()),tb=f.word();
    const auto ips=budget.take(f.word()),ip=f.word();
    if (ips) require(data(im,ip).bytes.size()>=8ull*ips);
    ExceptionPaths out{"MSVC FH3"};
    if (count) {
        auto tries=data(im,tb);
        for (unsigned i=0;i<count;++i) {
            const auto lo=tries.word(),hi=tries.word(),last=tries.word(),handlers=budget.take(tries.word());
            require(lo<=hi && hi<=last && last<=states_count && handlers);
            auto h=data(im,tries.word());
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
    }
    if (states_count) {
        auto entries=data(im,uw);
        for (unsigned i=0;i<states_count;++i) {
            entries.word();
            const auto dest=entries.word();
            if (dest) { target(im,dest); out.paths.push_back({dest,"cleanup",{}}); }
        }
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

ExceptionPaths lsda(const Image &im,const Image::RuntimePiece &fn,bool named,bool peer=false) {
    auto f=data(im,fn.handler_data);
    require(f.word(1)==0xff); // LPStart omitted: offsets use the current runtime entry.
    const auto types=f.word(1);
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
                if (!filter) detail+="cleanup";
                else {
                    require(filter>0 && type_width && std::uint64_t(filter)*type_width<=types_end-a.pos);
                    auto slot=data(im,types_end-static_cast<unsigned>(filter)*type_width);
                    require(slot.bytes.size()>=type_width);
                    const auto span=slot.bytes.first(type_width);
                    typed_catch=true;
                    detail+=std::all_of(span.begin(),span.end(),[](auto b){return b==0;}) ? "catch (...)" : "catch type#"+std::to_string(filter);
                }
                if (!next) break;
                const auto to=std::int64_t(displacement_at)+next;
                require(to>=action_table && to<types_end);
                addr=static_cast<std::uint32_t>(to);
            }
        } else detail="cleanup";
        detail+="; for "+at(lo)+".."+at(hi);
        if (auto jump=landing_jump(im,dest,fn.entry_end)) detail+="; jumps "+at(*jump);
        out.paths.push_back({dest,"landing pad",std::move(detail)});
    }
    require(named || peer || typed_catch);
    out.gnu_roots=named || peer || typed_catch;
    return out;
}
bool same_gnu_layout(const Image &im,const Image::RuntimePiece &fn) {
    for (const auto &peer:im.nearby_typed_records(fn)) {
        try {
            // An actual typed action, protected range and executable landing
            // pad must all validate for a separate owner of the same routine.
            lsda(im,peer,false);
            return true;
        } catch (const InvalidMetadata &) {}
    }
    return false;
}
} // namespace

ExceptionPaths exception_paths(const Image &im,const Image::RuntimePiece &fn,bool known_gnu) {
    if (!fn.handler || !fn.handler_data || im.at(fn.handler,true).empty()) return {"no language handler in PE unwind metadata"};
    try {
        const auto lang=personality(im,fn.handler);
        require(lang!=Language::Other);
        auto header=data(im,fn.handler_data);
        if (lang==Language::Gnu) return lsda(im,fn,true);
        if (lang==Language::Unknown && header.bytes.size()>=4 && header.bytes.front()==0xff) {
            try {
                return lsda(im,fn,false,known_gnu || (header.bytes[1]==0xff && same_gnu_layout(im,fn)));
            }
            catch (const InvalidMetadata &) {} // A private FH4 data RVA can also end in 0xff.
        }
        const auto info=header.word();
        if (lang==Language::Fh3 || (lang==Language::Unknown && (data(im,info).word()&0x1fffffff)==0x19930522))
            return fh3(im,info);
        return fh4(im,fn,info,lang==Language::Fh4);
    } catch (const InvalidMetadata &) {
        return {"exception handler "+at(fn.handler)+"; handler records unresolved"};
    }
}
NativeAnswer ExceptionPaths::page(unsigned limit,unsigned skip) const {
    NativeAnswer answer;
    answer.scope=format;
    const auto first=std::min<std::size_t>(skip,paths.size());
    const auto end=first+std::min<std::size_t>(limit,paths.size()-first);
    for (auto i=first;i<end;++i) {
        const auto &p=paths[i];
        answer.lines.push_back({p.entry,p.kind+(p.detail.empty() ? "" : " "+p.detail)});
    }
    answer.limited=end<paths.size();
    return answer;
}
} // namespace dfa::native
