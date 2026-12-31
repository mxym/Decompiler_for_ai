#include "native_pdb.hpp"
#include "native_image.hpp"
#include "dfa/mapped_file.hpp"
#include "dfa/utf8.hpp"
#include "mapped_file_path.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstring>
#include <map>
#include <mutex>

namespace dfa::native {
namespace {
using U32=std::uint32_t;
using Bytes=std::span<const std::uint8_t>;
using Buffer=std::vector<std::uint8_t>;
using View=std::string_view;
using Path=std::filesystem::path;
using Function=DebugTypes::Function;

// A missing, unsupported or inconsistent debug record never prevents a
// query on the image itself. All record offsets below include length/kind.
struct InvalidPdb {};
struct DifferentPdb {};
void check(bool ok) { if (!ok) throw InvalidPdb{}; }
Bytes part(Bytes bytes,std::size_t pos,std::size_t size) {
    check(pos<=bytes.size() && size<=bytes.size()-pos);
    return bytes.subspan(pos,size);
}
unsigned word(Bytes b,std::size_t pos) {
    auto s=part(b,pos,2);
    return s[0] | (unsigned(s[1])<<8);
}
U32 dword(Bytes b,std::size_t pos) {
    auto s=part(b,pos,4);
    return s[0] | (U32(s[1])<<8) | (U32(s[2])<<16) | (U32(s[3])<<24);
}
View string_at(Bytes bytes,std::size_t pos) {
    check(pos<bytes.size());
    auto text=bytes.subspan(pos);
    const auto end=std::find(text.begin(),text.end(),0);
    check(end!=text.end());
    return {reinterpret_cast<const char *>(text.data()),std::size_t(end-text.begin())};
}
bool identifier(View s) {
    auto alpha=[](char c){return c=='_' || (c>='a' && c<='z') || (c>='A' && c<='Z');};
    return !s.empty() && s.size()<=96 && alpha(s.front()) &&
           std::all_of(s.begin()+1,s.end(),[&](char c){return alpha(c) || (c>='0' && c<='9');});
}

using Identity=PeCodeView;
bool same_codeview(const Identity &a,const Identity &b) {
    return a.age==b.age && a.path==b.path && std::ranges::equal(a.guid,b.guid);
}

// Only the final component of the linker-supplied name is useful. Do not
// follow paths from the debug record, alternate streams or sibling links.
Path sibling(const Path &input,View path) {
    auto name=path.substr(path.find_last_of("/\\")+1);
    if (name.size()<=4 || name.size()>255 || name.find_first_of(":<>\"|?*")!=name.npos ||
        !valid_utf8(name) || std::any_of(name.begin(),name.end(),[](unsigned char c){return c<32;}))
        return {};
    std::string upper(name);
    for (auto &c:upper) if (c>='a' && c<='z') c=char(c-'a'+'A');
    if (!upper.ends_with(".PDB")) return {};
    auto stem=View(upper).substr(0,upper.find('.'));
    while (!stem.empty() && stem.back()==' ') stem.remove_suffix(1);
    if (stem=="CON" || stem=="PRN" || stem=="AUX" || stem=="NUL" ||
        (stem.size()==4 && (stem.starts_with("COM") || stem.starts_with("LPT"))))
        return {};
    return input.parent_path()/Path(std::u8string(name.begin(),name.end()));
}

// MSF 7 streams are logical byte sequences backed by noncontiguous pages.
// Directory and requested records are copied, never the entire PDB or TPI.
struct Stream {
    Bytes file,pages;
    U32 block=0,size=0;
    Bytes window(std::size_t pos) const {
        check(pos<size);
        const auto page=dword(pages,(pos/block)*4);
        check(page<file.size()/block);
        return part(file,std::size_t(page)*block+pos%block,std::min(block-pos%block,size-pos));
    }
    // Scalar metadata is naturally aligned and never crosses a page.
    unsigned u16(std::size_t pos) const {return word(window(pos),0);}
    U32 u32(std::size_t pos) const {return dword(window(pos),0);}
    Buffer copy(std::size_t pos,std::size_t count) const {
        check(pos<=size && count<=size-pos);
        Buffer result(count);
        for (std::size_t written=0;written<count;) {
            const auto page=window(pos+written);
            const auto n=std::min(page.size(),count-written);
            std::memcpy(result.data()+written,page.data(),n);
            written+=n;
        }
        return result;
    }
    std::size_t after_string(std::size_t pos,std::size_t end) const {
        check(pos<end && end<=size);
        const auto limit=std::min(end,pos+65536);
        while (pos<limit) {
            auto page=window(pos);
            page=page.first(std::min(page.size(),limit-pos));
            auto zero=std::find(page.begin(),page.end(),0);
            if (zero!=page.end()) return pos+std::size_t(zero-page.begin())+1;
            pos+=page.size();
        }
        throw InvalidPdb{};
    }
    unsigned record_size(std::size_t pos,std::size_t end) const {
        const auto n=u16(pos)+2;
        check(n>=4 && !(n%4) && pos+n<=end && end<=size);
        return n;
    }
};

struct Msf {
    MappedFile mapped;
    Buffer directory;
    std::vector<Stream> streams;

    Msf(const Path &path,const Identity &id):mapped(path) {
        constexpr char magic[]="Microsoft C/C++ MSF 7.00\r\n\x1a" "DS\0\0\0";
        const auto file=mapped.bytes();
        check(mapped.valid() && file.size()>=56 && !std::memcmp(file.data(),magic,sizeof(magic)-1));
        const U32 block=dword(file,32),blocks=dword(file,40),bytes=dword(file,44),map=dword(file,52);
        check(block>=512 && block<=32768 && std::has_single_bit(block) &&
              std::uint64_t(blocks)*block<=file.size() && map<blocks && bytes>=4 && bytes<=64*1024*1024);
        auto page_bytes=[&](std::size_t size){return 4*(size/block+(size%block!=0));};
        check(page_bytes(bytes)<=block);
        const auto index=part(file,std::size_t(map)*block,page_bytes(bytes));
        const auto data=file.first(std::size_t(blocks)*block);
        directory=Stream{data,index,block,bytes}.copy(0,bytes);
        const auto count=dword(directory,0);
        check(count>=4 && count<=65536);
        std::size_t cursor=4+4*count;
        for (U32 i=0;i<count;++i) {
            auto length=dword(directory,4+4*i);
            if (length==UINT32_MAX) length=0;
            auto pages=part(directory,cursor,page_bytes(length));
            streams.push_back({data,pages,block,length});
            cursor+=pages.size();
        }
        const auto info=stream(1);
        const auto age=info.u32(8);
        const auto guid=info.copy(12,16);
        if (age!=id.age || !std::ranges::equal(guid,id.guid)) throw DifferentPdb{};
    }
    Stream stream(unsigned i) const {
        check(i<streams.size());
        return streams[i];
    }
};

// DBI section contributions map a linker section/offset directly to the
// owning module. Use procedure end offsets to skip unrelated local records.
struct Procedure {
    Stream stream;
    std::size_t begin,end;
    U32 type;
    std::string name;
    bool optimized,assembler;
    U32 size,section,section_offset;
    bool c_arrays;

    std::vector<std::string> parameters(const std::vector<U32> &types,bool member) const {
        std::vector<std::string> locals,homes(types.size());
        if (types.empty() && !member) return {};
        std::size_t frame=0;
        unsigned budget=8192;
        for (auto p=begin;p<end && budget--;) {
            const auto n=stream.record_size(p,end);
            const auto kind=stream.u16(p+2);
            // Do not use parameters from a nested block or inline site.
            if (kind==0x1103 || kind==0x114d || kind==0x115d) break;
            if (kind==0x113e && n>=12 && (stream.u16(p+8)&1)) { // S_LOCAL, IsParameter
                check(!types.empty());
                if (locals.size()>=types.size() || stream.u32(p+4)!=types[locals.size()]) return {};
                const auto rec=stream.copy(p,n);
                const auto param=string_at(rec,10);
                if (!identifier(param)) return {};
                locals.emplace_back(param);
            } else if (kind==0x1012 && n>=8) { // S_FRAMEPROC
                frame=stream.u32(p+4);
            } else if (!optimized && kind==0x1111 && n>=16 && stream.u16(p+12)==335) { // S_REGREL32, RSP
                // Unoptimized MSVC uses the Win64 home/stack slots.
                const auto offset=stream.u32(p+4);
                if (types.empty() && offset>frame && offset-frame==8)
                    check(string_at(stream.copy(p,n),14)!="this");
                if (offset>frame && (offset-frame)%8==0 && (offset-frame)/8<=types.size()) {
                    const auto i=(offset-frame)/8-1;
                    const auto rec=stream.copy(p,n);
                    const auto param=string_at(rec,14);
                    if (stream.u32(p+8)==types[i] && identifier(param)) {
                        if (!homes[i].empty() && homes[i]!=param) return {};
                        homes[i]=param;
                    }
                }
            }
            p+=n;
        }
        if (locals.size()==types.size()) return locals;
        if (std::any_of(homes.begin(),homes.end(),[](const auto &s){return s.empty();})) return {};
        return homes;
    }
    // The top-level S_FRAMEPROC may follow inlined scopes. Neither a
    // home slot alone nor its contents establish an incoming argument.
    U32 parameter_frame() const {
        std::optional<U32> adjustment;
        unsigned budget=256;
        for (auto p=begin;p<end;) {
            check(budget--);
            const auto n=stream.record_size(p,end);
            const auto kind=stream.u16(p+2);
            if (kind==0x1103 || kind==0x114d || kind==0x115d) {
                check(n>=16);
                const auto finish=stream.u32(p+8);
                check(finish>=p+n && finish<=end-4 && stream.record_size(finish,end)==4 &&
                      stream.u16(finish+2)==(kind==0x1103 ? 6 : 0x114e));
                p=finish+4;
                continue;
            }
            if (kind==0x1012) {
                check(!adjustment && n==32);
                const auto frame=stream.u32(p+4),saved=stream.u32(p+16),flags=stream.u32(p+26);
                // A fixed RSP parameter base, no dynamic stack, non-local
                // transfers, handwritten prologue, SEH or naked procedure.
                check(!(flags&0xcf) && ((flags>>16)&3)==1 && !(frame%8) && !(saved%8) &&
                      frame<=4096 && saved<=64);
                adjustment=frame+saved;
            }
            p+=n;
        }
        check(adjustment.has_value());
        return *adjustment;
    }
    // For mixed inputs require a unique S_DEFRANGE_REGISTER at entry.
    // Beyond the first four slots an explicit entry RSP displacement
    // and a frame-relative declaration must independently agree.
    void verify_registers(std::span<const U32> expected,bool allow_this_home,unsigned result_slot) const {
        // The expected register array is in source order. CxxReturnUdt
        // occupies RCX or RDX without adding a named S_LOCAL parameter.
        const auto first_stack=result_slot<4 ? 3u : 4u;
        const bool stack=expected.size()>first_stack;
        const auto frame=stack ? parameter_frame() : 0;
        unsigned confirmed=0,framed=0,parameters_seen=0,slot=16,budget=256;
        for (auto p=begin;p<end;) {
            check(budget--);
            const auto n=stream.record_size(p,end);
            const auto kind=stream.u16(p+2);
            if (kind==0x113e && n>=12 && (stream.u16(p+8)&1)) {
                check(stream.u16(p+8)==1 && parameters_seen<expected.size());
                slot=parameters_seen++;
            } else if (slot<expected.size() && kind>=0x113f && kind<=0x1145) {
                const unsigned bit=1u<<slot;
                const auto displacement=8*(slot+1+unsigned(slot>=result_slot));
                if (kind==0x1144) { // S_DEFRANGE_FRAMEPOINTER_REL_FULL_SCOPE
                    check(n==8 && !(framed&bit) && (stack || (allow_this_home && !slot && (confirmed&bit))));
                    check(stream.u32(p+4)==(stack ? frame : parameter_frame())+displacement);
                    framed|=bit;
                    p+=n;
                    continue;
                }
                if (kind==0x1145) { // S_DEFRANGE_REGISTER_REL, RSP with no flags
                    check(slot>=first_stack && !(confirmed&bit) && n==20 && stream.u32(p+4)==335 &&
                          stream.u32(p+8)==displacement && stream.u32(p+12)==section_offset &&
                          stream.u16(p+16)==section && stream.u16(p+18) && stream.u16(p+18)<=size);
                    confirmed|=bit;
                    p+=n;
                    continue;
                }
                check((kind==0x1141 || (stack && kind==0x1142)) && n>=16 && stream.u16(p+12)==section);
                const auto offset=stream.u32(p+8),length=stream.u16(p+14);
                check(offset>=section_offset && offset-section_offset<size &&
                      length && length<=size-(offset-section_offset));
                if (offset==section_offset) {
                    if (kind==0x1142) { // S_DEFRANGE_FRAMEPOINTER_REL
                        check(slot>=first_stack && !(framed&bit) && stream.u32(p+4)==frame+displacement);
                        framed|=bit;
                    } else {
                        check(slot<first_stack && !(confirmed&bit) && stream.u16(p+4)==expected[slot] && !stream.u16(p+6));
                        confirmed|=bit;
                    }
                    // A gap beginning at zero invalidates the entry proof.
                    check(n<=1024);
                    unsigned previous=0;
                    for (unsigned i=16;i<n;i+=4) {
                        const auto gap=stream.u16(p+i),span=stream.u16(p+i+2);
                        check(gap && gap>=previous && span && gap+span<=length);
                        previous=gap+span;
                    }
                }
            } else {
                if (parameters_seen==expected.size() || kind==0x1103 || kind==0x114d || kind==0x115d) break;
                slot=16;
            }
            p+=n;
        }
        check(confirmed==(1u<<expected.size())-1);
        check((framed>>first_stack)==(confirmed>>first_stack));
    }
};

// The tilde is permitted only on a member that exactly repeats its
// enclosing class. Specialized classes are checked by template_owner().
bool plain_destructor(View name) {
    const auto sep=name.find("::~");
    if (sep==name.npos) return false;
    const auto owner=name.substr(0,sep);
    const auto scope=owner.rfind("::");
    return PdbTypes::valid_name(owner) && name.substr(sep+3)==owner.substr(scope==name.npos ? 0 : scope+2);
}

struct Modules {
    Stream dbi;
    std::size_t end,contributions,count,stride;
    explicit Modules(const Msf &msf,U32 age):dbi(msf.stream(3)) {
        check(dbi.size>=64 && dbi.u32(0)==UINT32_MAX && dbi.u32(8)==age && dbi.u16(58)==0x8664);
        end=64+std::size_t(dbi.u32(24));
        const auto size=dbi.u32(28);
        check(size>=4 && end+size<=dbi.size);
        const auto version=dbi.u32(end);
        if (version==0xeffe0000u+19970605u) stride=28;
        else if (version==0xeffe0000u+20140516u) stride=32;
        else throw InvalidPdb{};
        contributions=end+4;
        check(!((size-4)%stride));
        count=(size-4)/stride;
        // OMAP changes the coordinate system. Never interpret such
        // offsets as addresses in the current image without a mapping.
        const auto dbgsize=dbi.u32(48);
        check(dbgsize<=dbi.size-end-size);
        if (dbgsize>=10) {
            const auto at=dbi.size-dbgsize;
            check(dbi.u16(at+6)==0xffff && dbi.u16(at+8)==0xffff);
        }
    }
    // PUBLICS stores an address-ordered array of offsets into the global
    // symbol record stream. Look up one address without materializing or
    // walking either stream, then reject aliases at the same address.
    std::string function_public(const Msf &msf,unsigned section,U32 offset) const {
        const auto publics=msf.stream(dbi.u16(16)),symbols=msf.stream(dbi.u16(20));
        const auto hash=publics.u32(0),bytes=publics.u32(4);
        check(publics.size>=28 && hash>=16 && hash<=publics.size-28 && !(hash%4));
        check(bytes && !(bytes%4) && bytes<=publics.size-28-hash);
        check(publics.u32(28)==UINT32_MAX && publics.u32(32)==0xf12f091a &&
              publics.u32(36)==2ull*bytes && hash==16ull+2ull*bytes+publics.u32(40));
        auto position=[&](U32 i) {
            const auto pos=publics.u32(28+hash+i*4);
            check(!(pos%4) && symbols.record_size(pos,symbols.size)>=16 &&
                  symbols.u16(pos+2)==0x110e); // S_PUB32
            return pos;
        };
        auto address=[&](U32 i) {
            const auto pos=position(i);
            return std::pair{symbols.u16(pos+12),symbols.u32(pos+8)};
        };
        const auto wanted=std::pair{section,offset};
        U32 lo=0,hi=bytes/4;
        while (lo<hi) {
            const auto mid=lo+(hi-lo)/2;
            if (address(mid)<wanted) lo=mid+1;
            else hi=mid;
        }
        if (lo==bytes/4 || address(lo)!=wanted || (lo && address(lo-1)>=wanted) ||
            (lo+1<bytes/4 && address(lo+1)<=wanted)) return {};
        const auto pos=position(lo);
        // Require a native function and only record-alignment padding
        // after the terminating NUL. No alias or prefix matches.
        const auto length=symbols.record_size(pos,symbols.size);
        if ((symbols.u32(pos+4)&~1u)!=2 || length>1040) return {};
        const auto bytes_at_name=symbols.copy(pos+14,length-14);
        const auto name=string_at(bytes_at_name,0);
        if (name.size()>1024 || length!=((15+name.size()+3)&~std::size_t{3})) return {};
        return std::string(name);
    }
    bool matches_public(const Msf &msf,unsigned section,U32 offset,View name) const {
        return !name.empty() && function_public(msf,section,offset)==name;
    }
    unsigned owner(unsigned section,U32 offset) const {
        std::size_t lo=0,hi=count;
        while (lo<hi) {
            const auto mid=lo+(hi-lo)/2,p=contributions+mid*stride;
            const auto segment=dbi.u16(p);
            if (segment<section || (segment==section && dbi.u32(p+4)<=offset)) lo=mid+1;
            else hi=mid;
        }
        check(lo>0);
        const auto pos=contributions+(lo-1)*stride;
        auto covers=[&](std::size_t p) {
            return dbi.u16(p)==section && dbi.u32(p+8)<=INT32_MAX && offset>=dbi.u32(p+4) &&
                   offset-dbi.u32(p+4)<dbi.u32(p+8);
        };
        check(covers(pos) && (lo==1 || !covers(pos-stride)));
        return dbi.u16(pos+16);
    }
    std::size_t module_at(unsigned section,U32 offset) const {
        unsigned index=owner(section,offset);
        std::size_t module=64;
        for (unsigned i=0;i<index;++i) {
            module=dbi.after_string(module+64,end);
            module=(dbi.after_string(module,end)+3)&~std::size_t{3};
        }
        check(module+64<=end);
        return module;
    }
    Procedure find(const Msf &msf,unsigned section,U32 offset,DebugTypes::EntryEvidence *evidence=nullptr) const {
        const auto module=module_at(section,offset);
        auto symbols=msf.stream(dbi.u16(module+34));
        const auto bytes=dbi.u32(module+36);
        check(bytes>=4 && bytes<=symbols.size && symbols.u32(0)==4);
        bool assembler=false,compiler_seen=false,c_arrays=false;
        unsigned budget=131072;
        std::size_t p=4;
        for (;p<bytes && budget--;) {
            const auto n=symbols.record_size(p,bytes);
            const auto kind=symbols.u16(p+2);
            // The low byte of S_COMPILE2(_ST) / S_COMPILE3 flags is
            // the source language. Legacy S_COMPILE puts the CPU first.
            if (kind==1 || kind==0x1013 || kind==0x1116 || kind==0x113c) {
                check(n>=8);
                const auto flags=symbols.u16(p+4);
                const auto language=kind==1 ? flags>>8 : flags&0xff;
                assembler=language==3; // CV_CFL_MASM
                // A missing or conflicting module declaration is not proof
                // of C indexing. Check the x64 S_COMPILE3 fixed header.
                c_arrays=!compiler_seen && kind==0x113c && n>=28 &&
                         symbols.u16(p+8)==0xd0 && language<=1;
                compiler_seen=true;
            }
            if (kind==0x110f || kind==0x1110) { // S_LPROC32 / S_GPROC32
                check(n>=40);
                const std::size_t finish=symbols.u32(p+8);
                check(finish>=p+n && finish+4<=bytes && symbols.u16(finish+2)==6); // S_END
                const bool entry=symbols.u16(p+36)==section && symbols.u32(p+32)==offset;
                if (entry && evidence) *evidence=DebugTypes::EntryEvidence::Declared;
                if (entry && symbols.u32(p+16)) {
                    const auto record=symbols.copy(p,n);
                    const auto name=string_at(record,39);
                    check(PdbTypes::valid_name(name) || plain_destructor(name) || PdbTypes::member_operator(name).inputs ||
                          !PdbTypes::template_owner(name).empty());
                    return {symbols,p+n,finish,symbols.u32(p+28),std::string(name),
                            (record[38]&0x80)!=0,assembler,symbols.u32(p+16),section,offset,c_arrays};
                }
                p=finish+4;
            } else p+=n;
        }
        if (p==bytes && evidence && *evidence==DebugTypes::EntryEvidence::Uncertain)
            *evidence=DebugTypes::EntryEvidence::Absent;
        throw InvalidPdb{};
    }
};

enum Leaf : unsigned {
    VTableShape=0x000a,
    Modifier=0x1001,Pointer=0x1002,ProcedureType=0x1008,MemberFunction=0x1009,
    Arguments=0x1201,FieldList=0x1203,BitField=0x1205,
    BaseClass=0x1400,Index=0x1404,VFuncTab=0x1409,Array=0x1503,Class=0x1504,Structure=0x1505,Union=0x1506,
    Enumeration=0x1507,Alias=0x150a,
    Member=0x150d,StaticMember=0x150e,Method=0x150f,NestedType=0x1510,OneMethod=0x1511,NestedTypeEx=0x1512
};
U32 numeric(Bytes bytes,std::size_t &p) {
    const auto tag=word(bytes,p);
    p+=2;
    if (tag<0x8000) return tag;
    if (tag==0x8000) {
        auto n=part(bytes,p++,1)[0];
        check(n<128);
        return n;
    }
    if (tag==0x8001 || tag==0x8002) {
        auto n=word(bytes,p);
        p+=2;
        check(tag==0x8002 || n<=INT16_MAX);
        return n;
    }
    check(tag==0x8003 || tag==0x8004);
    auto n=dword(bytes,p);
    p+=4;
    check(tag==0x8004 || n<=INT32_MAX);
    return n;
}
// CodeView V1 name hash. A matching bucket is only a candidate.
U32 name_hash(View name) {
    Bytes bytes{reinterpret_cast<const std::uint8_t *>(name.data()),name.size()};
    U32 value=0;
    while (bytes.size()>=4) {
        value^=dword(bytes,0);
        bytes=bytes.subspan(4);
    }
    if (bytes.size()>=2) {
        value^=word(bytes,0);
        bytes=bytes.subspan(2);
    }
    if (!bytes.empty()) value^=bytes[0];
    value|=0x20202020;
    value^=value>>11;
    return value^(value>>16);
}

struct Tag {
    unsigned kind;
    bool forward;
    U32 list,size;
    std::string name,unique;
};
Tag tag(Bytes record) {
    const auto kind=word(record,2),options=word(record,6);
    check(kind==Structure || kind==Class || kind==Union);
    std::size_t pos=kind==Union ? 12 : 20;
    const auto size=numeric(record,pos);
    auto name=string_at(record,pos);
    auto unique=(options&0x200) ? string_at(record,pos+name.size()+1) : View{};
    return {kind,(options&0x80)!=0,dword(record,8),size,std::string(name),std::string(unique)};
}

// The TI-to-offset checkpoints in the TPI hash stream index variable
// length type records. Seek to the closest checkpoint below a requested TI.
struct Types {
    Stream data,hash;
    U32 first,last,buckets=0;
    std::size_t header,end,offsets=0,count=0,values=0;
    // Guarded by State::mutex. Only materialized for a forward reference
    // whose hash table is too large for one normal window and <=512 KiB.
    mutable std::vector<U32> chains;
    explicit Types(const Msf &msf):data(msf.stream(2)) {
        check(data.size>=56);
        header=data.u32(4);
        first=data.u32(8);
        last=data.u32(12);
        end=header+data.u32(16);
        check(header>=56 && end<=data.size && first==0x1000 && last>first && last-first<=(end-header)/4);
        if (data.u16(20)==0xffff) return;
        hash=msf.stream(data.u16(20));
        if (const auto length=data.u32(44)) {
            offsets=data.u32(40);
            count=length/8;
            check(length%8==0 && offsets+length<=hash.size);
        }
        if (data.u32(24)==4 && data.u32(36)==(last-first)*4) {
            values=data.u32(32);
            check(values+data.u32(36)<=hash.size);
            buckets=data.u32(28);
        }
    }
    std::size_t seek(U32 id) const {
        check(id>=first && id<last);
        std::size_t lo=0,hi=count;
        while (lo<hi) {
            const auto mid=lo+(hi-lo)/2;
            if (hash.u32(offsets+mid*8)<=id) lo=mid+1;
            else hi=mid;
        }
        auto p=header;
        U32 current=first;
        if (lo) {
            const auto index=offsets+(lo-1)*8;
            current=hash.u32(index);
            p+=hash.u32(index+4);
        }
        check(current>=first && current<=id && id-current<4096 && p<end);
        for (;current<id;++current) p+=data.record_size(p,end);
        return p;
    }
    Buffer record(U32 id) const {
        const auto p=seek(id);
        return data.copy(p,data.record_size(p,end));
    }
    U32 head(U32 bucket) const {
        const auto n=last-first;
        if (chains.empty()) {
            // Heads and links are type indices. Zero terminates a chain.
            // Publish only a complete index, never a prefix of a bad stream.
            std::vector<U32> index(n*2);
            Bytes page;
            for (U32 i=0;i<n;++i) {
                if (page.empty()) page=hash.window(values+i*4);
                auto &slot=index[dword(page,0)%n];
                index[n+i]=slot;
                slot=first+i;
                page=page.subspan(4);
            }
            chains=std::move(index);
        }
        return chains[bucket%n];
    }
    Tag definition(U32 id) const {
        auto decl=tag(record(id));
        if (!decl.forward) return decl;
        // Forward and complete types have distinct indices. A hash match
        // only selects candidates, including possible conflicting layouts.
        std::optional<Tag> found;
        unsigned budget=128;
        const auto consider=[&](U32 i) {
            if (i==id) return true;
            if (!budget--) return false;
            const auto pos=seek(i);
            if (data.u16(pos+2)!=decl.kind) return true;
            auto candidate=tag(data.copy(pos,data.record_size(pos,end)));
            if (candidate.forward || candidate.name!=decl.name || candidate.unique!=decl.unique) return true;
            if (found && (found->list!=candidate.list || found->size!=candidate.size)) return false;
            found=std::move(candidate);
            return true;
        };
        constexpr U32 radius=4096,window=2*radius+1;
        const auto n=last-first,bucket=buckets ? name_hash(decl.name)%buckets : 0;
        if (buckets && n>window && n<=131072) {
            unsigned probes=1024;
            for (auto i=head(bucket);i;i=chains[n+(i-first)]) {
                if (!probes--) return decl;
                if (hash.u32(values+(i-first)*4)==bucket && !consider(i)) return decl;
            }
        } else {
            // Include the far edge when the whole table fits one window.
            // Very large PDBs retain a bounded, local page walk.
            const U32 reach=!buckets ? 64 : n<=window ? window-1 : radius;
            const auto begin=id-std::min(id-first,reach),stop=std::min(last,id+reach+1);
            Bytes page;
            for (auto i=begin;i<stop;++i) {
                if (buckets) {
                    if (page.empty()) page=hash.window(values+(i-first)*4);
                    const auto key=dword(page,0);
                    page=page.subspan(4);
                    if (key!=bucket) continue;
                }
                if (!consider(i)) return decl;
            }
        }
        if (found) return std::move(*found);
        return decl;
    }
};
struct Type {
    std::string name;
    unsigned size=0;
    U32 record=0,embedded=0;
    unsigned bit_count=0,bit_position=0;
    U32 array_count=0,array_columns=0;
    std::string enumeration{};
    bool floating() const { return name=="f32" || name=="f64"; }
};
Type primitive(U32 id) {
    switch (id) {
    case 0x03: return {"void"};
    case 0x30: return {"bool",1};
    case 0x10: case 0x68: return {"i8",1};
    case 0x20: case 0x69: return {"u8",1};
    case 0x11: case 0x72: return {"i16",2};
    case 0x21: case 0x73: return {"u16",2};
    case 0x12: case 0x74: return {"i32",4};
    case 0x22: case 0x75: return {"u32",4};
    case 0x13: case 0x76: return {"i64",8};
    case 0x23: case 0x77: return {"u64",8};
    default: return {};
    }
}
bool record_name(View name) {
    static constexpr View reserved[]{"fn","char","wchar_t","void","bool","u8","i8","u16","i16",
                                     "u32","i32","u64","i64","f32","f64","bits8","bits16","bits32","bits64"};
    return PdbTypes::valid_name(name) &&
           std::find(std::begin(reserved),std::end(reserved),name)==std::end(reserved);
}

enum class Use { Result,Parameter,Field,Alternative };
// A pointer to a procedure names one ordinary integer-register slot.
// Its pointee's parameters and calling convention do not describe this call.
Type resolve(const Types &types,U32 id,Use use=Use::Result,bool register_inputs=false) {
    unsigned pointers=0;
    U32 array_bytes=0,element_id=0;
    std::string enumeration;
    bool reference=false;
    for (unsigned depth=0;depth<24;++depth) {
        if (id<0x1000) {
            if (reference) return {};
            if (use==Use::Alternative) {
                // Only the extent is needed. No signature or field type
                // is inferred from the possibly inactive member.
                if ((id&0xf00)==0x600 || id==0x41) return {{},8};
                if (id==0x40) return {{},4};
                if (id==0x70 || id==0x71) return {{},id==0x70 ? 1u : 2u};
            }
            // T_REAL32 and T_REAL64 have a known member width, but do
            // not qualify as integer arguments, results or enum bases.
            const bool fp=(use==Use::Field || ((use==Use::Parameter || use==Use::Result) && register_inputs)) &&
                          !pointers && (id==0x40 || id==0x41);
            if (array_bytes || fp) {
                auto element=fp ? (id==0x40 ? Type{"f32",4} : Type{"f64",8}) : primitive(id);
                if (!array_bytes) return element;
                if (id==0x70) element={"char",1};
                if (id==0x71) element={"wchar_t",2};
                if (!element.size || array_bytes%element.size) return {};
                element.array_count=array_bytes/element.size;
                element.size=array_bytes;
                return element;
            }
            if ((id&0xf00)==0x600) { // simple 64-bit pointer type
                if (++pointers>8) return {};
                id&=255;
            }
            auto value=primitive(id);
            if (pointers) {
                if (id==0x70) value.name="char";
                if (id==0x71) value.name="wchar_t";
                if (id==0x40) value.name="f32";
                if (id==0x41) value.name="f64";
                if (!value.name.empty()) return {value.name+std::string(pointers,'*'),8};
            }
            value.enumeration=std::move(enumeration);
            return value;
        }
        auto rec=types.record(id);
        const auto kind=word(rec,2);
        if (kind==Modifier || kind==Alias) {
            id=dword(rec,4); // qualifiers do not change layout
        } else if (kind==Enumeration) {
            // LF_ENUM carries the integer underlying type separately from
            // the named values. Only use that type for a complete record.
            if (reference || (word(rec,6)&0x80)) return {};
            id=dword(rec,8);
            if (!primitive(id).size || id==0x30) return {};
            const auto name=string_at(rec,16);
            if (!pointers && !array_bytes && record_name(name)) enumeration=name;
            const auto list=dword(rec,12);
            if (word(rec,4) && !list) return {};
            if (list && types.data.u16(types.seek(list)+2)!=FieldList) return {};
        } else if (kind==Array && use==Use::Field && !pointers) {
            // Each LF_ARRAY stores a byte extent, not an element count.
            const auto index=primitive(dword(rec,8));
            if (!index.size || index.name=="bool") return {};
            std::size_t pos=12;
            const auto bytes=numeric(rec,pos);
            if (!bytes) return {};
            string_at(rec,pos);
            if (array_bytes) {
                // Require exactly two directly linked array records and a
                // primitive integer leaf. Never flatten an unsupported rank.
                if (id!=element_id || array_bytes%bytes) return {};
                auto leaf=primitive(dword(rec,4));
                if (!leaf.size || bytes%leaf.size) return {};
                leaf.array_count=array_bytes/leaf.size;
                leaf.array_columns=bytes/leaf.size;
                leaf.size=array_bytes;
                return leaf;
            }
            array_bytes=bytes;
            id=element_id=dword(rec,4);
        } else if (array_bytes) {
            return {}; // no pointers, arrays of records, or strided arrays
        } else if (kind==Pointer) {
            const auto attrs=dword(rec,8);
            if (reference || ((attrs>>13)&63)!=8) return {};
            if (use==Use::Alternative && (attrs&255)==0x0c) return {{},8};
            // A direct lvalue reference to a class/struct is one Win64
            // address argument. Do not apply it to fields or results.
            if ((attrs&255)==0x2c && use==Use::Parameter && !pointers) reference=true;
            else if ((attrs&255)!=0x0c || ++pointers>8) return {};
            id=dword(rec,4);
        } else if (pointers && kind==ProcedureType && rec.size()>=16) {
            return {"fn"+std::string(pointers,'*'),8};
        } else if (!pointers && kind==BitField && use==Use::Field) {
            // LF_BITFIELD is not a parameter or return type. Resolve
            // only its integer storage type, including aliases/enums.
            // Use::Result blocks a second LF_BITFIELD and any recursion.
            check(rec.size()>=10 && rec[8]);
            auto base=resolve(types,dword(rec,4),Use::Result);
            check(base.size && !base.name.empty() && base.size<=8 && !base.name.ends_with('*') &&
                  unsigned(rec[8])+rec[9]<=8*base.size);
            return {std::move(base.name),0,0,0,rec[8],rec[9]};
        } else if (kind==Class || kind==Structure || kind==Union) {
            if (reference && kind==Union) return {};
            if (!pointers && !reference) return {{},0,0,id};
            const auto info=tag(rec);
            if (!record_name(info.name)) return {};
            if (reference) return {info.name+"&",8,id};
            return {info.name+std::string(pointers,'*'),8,pointers==1 ? id : 0u};
        } else return {};
    }
    return {};
}

struct Layout {
    struct Field {
        U32 offset;
        Type type;
        std::string name;
        U32 union_list=0;
        unsigned address_length=0;
    };
    std::string name;
    U32 size;
    std::vector<Field> fields;
    std::vector<Function::VTable> vtables;
    bool alternatives=false,complete_list=false;
    Layout(const Types &types,U32 list,U32 bytes):size(bytes),alternatives(true) {
        unsigned budget=64;
        members(types,Tag{Union,false,list,bytes,{},{}},0,{},0,{},budget);
        check(budget!=0);
    }
    Layout(const Types &types,U32 id) {
        auto layout=types.definition(id);
        name=layout.name;
        size=layout.size;
        unsigned budget=1024;
        complete_list=members(types,layout,0,{},0,{},budget);
        if (!complete_list) vtables.clear();
    }
    // A partially decoded list still supplies its own explicit members.
    // Only a complete list can prove that an inherited name is visible.
    bool members(const Types &types,const Tag &layout,U32 base,const std::string &prefix,
                 unsigned depth,std::array<U32,4> enclosing,unsigned &member_budget) {
        if ((layout.kind==Union && !alternatives) || layout.forward || !layout.list || depth>=enclosing.size()) return false;
        check(std::find(enclosing.begin(),enclosing.end(),layout.list)==enclosing.end());
        enclosing[depth]=layout.list;
        std::uint64_t last_bit=0;
        struct Base { U32 offset,type; };
        std::vector<Base> bases;
        U32 first=layout.size;
        bool complete=true,bases_first=true,vtable=false,shape=false;
        std::vector<std::string> declared;
        U32 list=layout.list;
        for (unsigned page=0;page<8 && list && member_budget;++page) {
            const auto rec=types.record(list);
            check(word(rec,2)==FieldList);
            list=0;
            for (std::size_t p=4;p<rec.size() && member_budget;) {
                --member_budget;
                const auto kind=word(rec,p);
                if (kind!=BaseClass) bases_first=false;
                if (kind==Index) {
                    list=dword(rec,p+4);
                    if (!list || p+8!=rec.size()) complete=false;
                    break;
                }
                auto name_pos=p+8;
                if (kind==Member) {
                    const auto field_type=resolve(types,dword(rec,p+4),alternatives ? Use::Alternative : Use::Field);
                    const auto offset=numeric(rec,name_pos);
                    first=std::min(first,offset);
                    const auto field=string_at(rec,name_pos);
                    auto bytes=field_type.size;
                    std::optional<Tag> child;
                    if (field_type.embedded) {
                        child=types.definition(field_type.embedded);
                        if (!child->forward) bytes=child->size;
                    }
                    // Bit fields reserve only their own bits. A surrounding
                    // byte or word read cannot be named after one of them.
                    const auto bit=std::uint64_t(offset)*8+field_type.bit_position;
                    const auto length=field_type.bit_count ? field_type.bit_count : std::uint64_t(bytes)*8;
                    if (layout.kind==Union) check(!offset);
                    else check(bit>=last_bit);
                    check(bit+length<=std::uint64_t(layout.size)*8);
                    // An anonymous union can appear as overlapping direct
                    // members, even when one of their types is unsupported.
                    last_bit=bit+std::max<std::uint64_t>(length,1);
                    if ((bytes || field_type.bit_count) && identifier(field) && prefix.size()+field.size()<=256) {
                        auto path=prefix+std::string(field);
                        const auto direct=prefix.empty() ? static_cast<unsigned>(path.size()) : 0u;
                        if (field_type.bit_count) {
                            fields.push_back({base+offset,field_type,std::move(path)});
                        } else if (child && child->kind==Union) {
                            // A full or partial access can identify this
                            // storage slot but cannot select an active variant.
                            if (child->list && bytes<=(1u<<20) &&
                                word(types.record(child->list),2)==FieldList)
                                fields.push_back({base+offset,{"bits"+std::to_string(bytes*8),bytes},
                                                  std::move(path),child->list,direct});
                        } else if (child) {
                            const auto begin=fields.size();
                            const bool known=members(types,*child,base+offset,path+".",depth+1,enclosing,
                                                     member_budget);
                            if (!known) {
                                fields.erase(std::remove_if(fields.begin()+begin,fields.end(),
                                    [](const Field &f){ return f.type.array_columns!=0; }),fields.end());
                            }
                            // Inherited fields can follow the derived
                            // ones in this list. Check physical offsets.
                            for (auto i=begin;i<fields.size();++i) {
                                if (!known || fields[i].type.bit_count) fields[i].address_length=0;
                                else if (fields[i].offset==base+offset)
                                    fields[i].address_length=static_cast<unsigned>(path.size());
                            }
                        } else
                            fields.push_back({base+offset,field_type,std::move(path),0,direct});
                    }
                } else if (kind==OneMethod) {
                    const auto property=(word(rec,p+2)>>2)&7;
                    if (property==4 || property==6) name_pos+=4;
                } else if (kind==BaseClass || kind==VFuncTab) {
                    check(!alternatives);
                    if (kind==BaseClass) {
                        const auto offset=numeric(rec,name_pos);
                        const auto id=dword(rec,p+4);
                        // Only contiguous LF_BCLASS records with increasing
                        // explicit offsets. Virtual bases need a runtime
                        // adjustment and never enter this projection.
                        if (page || !bases_first || !id || word(rec,p+2)>3 ||
                            (bases.empty() ? offset!=0 : offset<=bases.back().offset)) complete=false;
                        else bases.push_back({offset,id});
                    } else {
                        if (vtable) complete=false;
                        vtable=true;
                        if (prefix.empty() && !page && p==4 && !word(rec,p+2)) {
                            const auto ptr=types.record(dword(rec,p+4));
                            const auto attrs=dword(ptr,8);
                            if (word(ptr,2)==Pointer && (attrs&255)==0x0c && ((attrs>>13)&63)==8) {
                                const auto table=types.record(dword(ptr,4));
                                shape=word(table,2)==VTableShape && word(table,4) &&
                                      6u+(word(table,4)+1u)/2<=table.size();
                            }
                        }
                    }
                    p=(name_pos+3)&~std::size_t{3};
                    continue;
                } else if (kind!=StaticMember && kind!=Method && kind!=NestedType && kind!=NestedTypeEx) {
                    check(!alternatives);
                    return false; // includes virtual bases and unknown variable-length records
                }
                const auto declared_name=string_at(rec,name_pos);
                if (!bases.empty()) {
                    if (declared_name.empty()) complete=false;
                    else if (identifier(declared_name)) declared.emplace_back(declared_name);
                }
                p=(name_pos+declared_name.size()+4)&~std::size_t{3};
            }
        }
        if (alternatives) check(!list);
        if (list || !member_budget || !complete || (vtable && (!bases.empty() || first<8))) return false;
        if (bases.empty()) {
            if (shape && record_name(layout.name)) vtables.push_back({name,layout.name,base});
            return true;
        }
        const auto own=fields.size();
        const auto old_tables=vtables.size();
        try {
            for (std::size_t i=0;i<bases.size();++i) {
                const auto [offset,type]=bases[i];
                const auto limit=i+1==bases.size() ? first : bases[i+1].offset;
                const auto ancestor=types.definition(type);
                check(limit<=first && offset<limit && ancestor.kind!=Union && ancestor.name!=layout.name &&
                      ancestor.size && ancestor.size<=limit-offset);
                check(members(types,ancestor,base+offset,prefix,depth+1,enclosing,member_budget));
            }
            // A direct declaration can hide a base member. Multiple
            // bases can also contribute the same name. Keep secondary
            // subobjects as physical vptr evidence only, without a
            // guess about C++ member lookup or adjustments to this.
            if (bases.size()!=1) {
                fields.resize(own);
                return true;
            }
            std::sort(declared.begin(),declared.end());
            const auto hidden=[&](const Field &field) {
                const auto path=View(field.name).substr(prefix.size());
                return std::binary_search(declared.begin(),declared.end(),path.substr(0,path.find('.')));
            };
            fields.erase(std::remove_if(fields.begin()+own,fields.end(),hidden),fields.end());
            return true;
        } catch (const InvalidPdb &) {
            // A missing base definition cannot invalidate direct offsets.
        }
        fields.resize(own);
        vtables.resize(old_tables);
        return false;
    }
};

// Functions in the same session frequently use the same record. Keep
// pointer targets separate to bound memory even for cyclic type graphs.
struct Layouts {
    std::map<U32,Layout> entries;
    std::size_t fields=0;
    const Layout &get(const Types &types,U32 id) {
        if (auto i=entries.find(id);i!=entries.end()) return i->second;
        auto layout=Layout(types,id);
        const auto count=layout.fields.size()+layout.vtables.size();
        if (entries.size()>=128 || fields+count>4096) {
            entries.clear();
            fields=0;
        }
        fields+=count;
        return entries.emplace(id,std::move(layout)).first->second;
    }
};

struct Reader {
    const Types &types;
    Layouts &layouts;
    Function function{};
    U32 result_id=0;
    U32 floating_members=0,matrix_members=0;
    bool members_full() const { return function.members.size()>=1024+floating_members+matrix_members; }
    // Limit expansion to the signature's records and their pointer fields.
    // Resolving one function must not walk the entire application type graph.
    struct Request {U32 id; unsigned depth;};
    std::vector<Request> pending;
    std::map<std::string,U32> records;
    Reader(const Types &t,Layouts &l):types(t),layouts(l) {}
    void include(const Type &type,unsigned depth) {
        if (!type.record || depth>=3 || pending.size()>=24) return;
        auto [it,inserted]=records.emplace(type.name.substr(0,type.name.size()-1),type.record);
        if (inserted) pending.push_back({type.record,depth});
        else check(it->second==type.record);
    }
    void fields(Request request,bool c_arrays) {
        // Only proven pointer/reference slots reach this expansion.
        // An ambiguous referent (e.g. an anonymous union) invalidates its
        // whole layout, not the separate pointer or sibling declarations.
        const Layout *layout;
        try { layout=&layouts.get(types,request.id); }
        catch (const InvalidPdb &) { return; }
        function.vtables.insert(function.vtables.end(),layout->vtables.begin(),layout->vtables.end());
        for (const auto &field:layout->fields) {
            if (members_full()) break;
            if (field.type.bit_count) {
                function.members.push_back({layout->name,field.offset+field.type.bit_position/8,
                    {field.type.name,field.name},layout->size,0,0,0,0,field.type.bit_position%8,field.type.bit_count});
                continue;
            }
            // Layouts are cached by TPI id across modules. Apply the
            // source language to this procedure only, never to the cache.
            if (field.type.array_columns) {
                if (!c_arrays || !layout->complete_list || matrix_members>=128) continue;
                ++matrix_members;
            }
            if (field.type.floating()) {
                if (floating_members>=256) continue;
                ++floating_members;
            }
            function.members.push_back({layout->name,field.offset,{field.type.name,field.name,field.type.enumeration},layout->size,
                                        field.type.array_count,
                                        field.union_list ? PdbTypes::union_tag|field.union_list : 0,
                                        layout->complete_list ? field.address_length : 0u,field.type.array_columns});
            include(field.type,request.depth+1);
        }
    }
    DebugTypes::ReturnHint result_hint() const {
        using Kind=DebugTypes::ReturnHint::Kind;
        constexpr auto pdb=DebugTypes::ReturnHint::Source::Pdb;
        U32 id=result_id;
        for (unsigned depth=0;depth<24;++depth) {
            if (id<0x1000) {
                if (id==0x03) return {Kind::Void,0,pdb};
                if (id==0x40 || id==0x41) return {Kind::Float,id==0x40 ? 32u : 64u,pdb};
                if (id==0x640 || id==0x641) return {Kind::Pointer,64,pdb};
            } else {
                const auto record=types.record(id);
                const auto kind=word(record,2);
                if (kind==Modifier || kind==Alias) {
                    id=dword(record,4);
                    continue;
                }
                if (kind==Pointer) {
                    const auto attrs=dword(record,8),target=dword(record,4);
                    if (((attrs>>13)&63)!=8 || !target || target==id) return {};
                    if (target>=0x1000) types.seek(target);
                    if ((attrs&255)==0x0c) return {Kind::Pointer,64,pdb};
                    if ((attrs&255)==0x2c && target!=3) return {Kind::Reference,64,pdb};
                    return {};
                }
                if (kind!=Enumeration) return {};
            }
            const auto t=resolve(types,id);
            if (!t.size) return {};
            if (t.name=="bool") return {Kind::Boolean,8,pdb};
            if (t.name.ends_with('*')) return {Kind::Pointer,64,pdb};
            return {t.name.starts_with('i') ? Kind::Signed : Kind::Unsigned,8*t.size,pdb};
        }
        return {};
    }
    Function read(const Procedure &proc,U32 entry,const Image &image,bool register_inputs) {
        const auto signature=types.record(proc.type);
        const bool member=word(signature,2)==MemberFunction;
        check(member || word(signature,2)==ProcedureType);
        const auto op=PdbTypes::member_operator(proc.name);
        const auto specialization=PdbTypes::template_owner(proc.name);
        if (op.inputs || !specialization.empty() || plain_destructor(proc.name))
            check(register_inputs && member && !proc.assembler);
        const unsigned cc=member ? 16 : 8;
        check(signature.size()>=(member ? 28u : 16u) && signature[cc]==0);
        const bool udt_return=signature[cc+1]==1; // CxxReturnUdt only
        std::vector<U32> ids;
        Type receiver;
        if (member) {
            // LF_MFUNCTION omits this from its argument list. Require
            // the class, procedure name, pointer type and local symbol
            // to agree before assigning the first Win64 argument slot.
            check(!dword(signature,24));
            const auto owner=dword(signature,8),self=dword(signature,12);
            const auto info=tag(types.record(owner));
            check(info.kind!=Union);
            if (specialization.empty()) check(PdbTypes::valid_name(info.name));
            else check(self && (!signature[cc+1] || signature[cc+1]==8) && info.name==specialization);
            const View name=proc.name;
            check(name.starts_with(info.name+"::"));
            const auto method=name.substr(info.name.size()+2);
            const auto sep=info.name.rfind("::");
            const auto owner_name=View(info.name).substr(sep==View::npos ? 0 : sep+2);
            if (method==owner_name || method.starts_with('~')) {
                // Only ordinary constructor/destructor records. Reject
                // virtual-base initialization and deleting variants with
                // additional flags or parameters.
                const bool destructor=method.starts_with('~');
                check(register_inputs && !proc.assembler && signature[cc+1]==(destructor ? 8 : 2) &&
                      dword(signature,4)==3 && self &&
                      (!destructor || (method.substr(1)==owner_name && !word(signature,cc+2))));
                const auto pointer=types.record(self);
                check(word(pointer,2)==Pointer && dword(pointer,4)==owner && dword(pointer,8)==0x1000c);
                function.constructor=!destructor;
                function.destructor=destructor;
            } else {
                check((!signature[cc+1] || udt_return) &&
                      (identifier(method) || (self && DebugTypes::member_operator(method).inputs)));
            }
            if (self) {
                if (specialization.empty()) receiver=resolve(types,self,Use::Parameter);
                else {
                    // Use the actual specialization's type index. Never
                    // infer its fields, arguments or size from the spelling.
                    const auto pointer=types.record(self);
                    check(word(pointer,2)==Pointer && dword(pointer,8)==0x1000c);
                    const auto referent=dword(pointer,4);
                    if (referent!=owner) {
                        const auto mod=types.record(referent);
                        check(word(mod,2)==Modifier && word(mod,8)==1 && dword(mod,4)==owner);
                    }
                    receiver={info.name+"*",8,owner};
                }
                check(receiver.record==owner && receiver.name==info.name+"*");
                ids.push_back(self);
            }
        }
        const bool instance=!ids.empty();
        const auto count=word(signature,cc+2);
        // MASM emits the same LF_PROCEDURE void() for PROC labels with
        // different inputs and results. It supplies no C prototype here.
        check(!proc.assembler || member || count || dword(signature,4)!=3);
        const auto args=types.record(dword(signature,cc+4));
        check(count+ids.size()<=64 && word(args,2)==Arguments && dword(args,4)==count);
        for (unsigned i=0;i<count;++i) ids.push_back(dword(args,8+4*i));
        // The procedure, calling convention, owner and argument list are
        // established. A missing local name cannot change the result type.
        if (!proc.assembler && !signature[cc+1] && specialization.empty()) result_id=dword(signature,4);
        const auto names=proc.parameters(ids,member);
        check(names.size()==ids.size());
        const auto result=resolve(types,dword(signature,4),op.self_reference ? Use::Parameter : Use::Result,
                                  register_inputs && !proc.assembler && !signature[cc+1]);
        if (result.embedded) {
            // The C++ UDT flag can mark even an eight-byte class as
            // indirect. A plain free-function result instead needs
            // ordinary fields spanning more than one eightbyte.
            check(register_inputs && !proc.assembler && !op.inputs && specialization.empty() &&
                  ids.size()>unsigned(instance) && ids.size()<=(udt_return ? 15u : 3u) &&
                  (udt_return || (!instance && !signature[cc+1])));
            const auto &layout=layouts.get(types,result.embedded);
            check(layout.complete_list && record_name(layout.name) && layout.name!="sret" &&
                  layout.size && layout.size<=(1u<<20));
            bool first=false,later=false;
            for (const auto &field:layout.fields) {
                if (field.union_list || field.type.array_count || field.type.bit_count) continue;
                first|=!field.offset;
                later|=field.offset>=8;
            }
            check(first && (udt_return || (layout.size>8 && later)));
            function.hidden_result=true;
            function.result_after_this=instance;
            function.result={layout.name,proc.name};
            include({layout.name+"*",8,result.embedded},0);
        } else {
            check(!udt_return && (result.size || result.name=="void"));
            function.result={result.name,proc.name,result.enumeration};
            include(result,0);
        }
        if (op.inputs) {
            check(instance && ids.size()==op.inputs);
            if (op.self_reference) check(result.record==dword(signature,8) && result.name.ends_with('&'));
            else check(result.name=="bool");
        }
        function.entry=entry;
        std::array<U32,16> slots{};
        unsigned floating=0;
        bool has_gpr=false;
        register_inputs=register_inputs && !proc.assembler &&
                        (!signature[cc+1] || function.constructor || function.destructor || function.hidden_result) &&
                        ids.size()+function.hidden_result<=slots.size();
        for (unsigned i=0;i<ids.size();++i) {
            if (member) check((names[i]=="this")==(instance && !i));
            // Repeated __formal placeholders would fail the project's
            // uniqueness check. Keep the result evidence available here.
            check(std::find(names.begin(),names.begin()+i,names[i])==names.begin()+i);
            auto type=!i && instance ? std::move(receiver) : resolve(types,ids[i],Use::Parameter,register_inputs);
            check(type.size!=0);
            // Corroborate the reserved slot using the next actual GPR
            // argument, including when this itself consumes RCX.
            if (function.hidden_result) check(names[i]!="sret" && (i!=unsigned(instance) || !type.floating()));
            if (register_inputs) {
                // CodeView IDs for the four low bytes, words, dwords and
                // qwords of RCX/RDX/R8/R9 and the low XMM scalar lanes.
                static constexpr U32 gpr[][4]={{2,3,344,345},{10,11,352,353},
                                                {18,19,360,361},{330,331,336,337}};
                const auto slot=i+(function.hidden_result && i>=unsigned(instance));
                if (type.floating()) {
                    ++floating;
                    if (slot<4) slots[i]=type.size==4 ? 162+4*slot : 194+slot;
                } else {
                    check(type.size<=8 && std::has_single_bit(type.size));
                    if (slot<4) {
                        has_gpr=true;
                        slots[i]=gpr[std::countr_zero(type.size)][slot];
                    }
                }
            }
            function.parameters.push_back({type.name,names[i],type.enumeration});
            include(type,0);
        }
        const bool verify_this=function.constructor || function.destructor || !specialization.empty() || function.result_after_this;
        if (floating || result.floating() || op.inputs || verify_this || function.hidden_result) {
            check(register_inputs && has_gpr && !image.vectorcall_entry(entry));
            proc.verify_registers(std::span<const U32>(slots).first(ids.size()),verify_this,
                                  function.hidden_result ? unsigned(instance) : UINT32_MAX);
        }
        for (std::size_t i=0;i<pending.size() && !members_full();++i) fields(pending[i],proc.c_arrays);
        return std::move(function);
    }
};

using Locals=PdbTypes::Locals;
void local_fields(const Layout &layout,std::vector<Locals::Field> &fields,unsigned &budget) {
    // Local field paths have only one subscript. Keep containing storage
    // for overlap checks without emitting a flattened matrix subscript.
    const auto supported=[](const auto &field) {
        return !field.type.floating() && !field.type.array_columns && !field.type.bit_count;
    };
    const auto count=std::count_if(layout.fields.begin(),layout.fields.end(),supported);
    if (static_cast<unsigned>(count)>budget) return;
    budget-=static_cast<unsigned>(count);
    for (const auto &field:layout.fields) {
        if (!field.union_list && supported(field))
            fields.push_back({field.name,field.offset,field.type.size,field.type.array_count});
    }
}

// S_DEFRANGE_REGISTER uses CodeView register numbers, not instruction
// register indices. Subtract all unavailable byte intervals before use.
bool register_ranges(Locals &out,Bytes record,U32 first,U32 length,const std::string &name,U32 type) {
    static constexpr View regs[]{"rax","rbx","rcx","rdx","rsi","rdi","","",
                                 "r8","r9","r10","r11","r12","r13","r14","r15"};
    const auto id=word(record,4);
    if (id<328 || id>343 || regs[id-328].empty()) return true;
    if (record.size()%4 || out.registers.size()+1+(record.size()-16)/4>512) return false;
    // Unusable declarations still block an ambiguous register assignment.
    const auto label=word(record,6) ? std::string{} : name;
    U32 pos=0;
    for (std::size_t i=16;i<record.size();i+=4) {
        const auto gap=word(record,i),size=word(record,i+2);
        if (gap<pos || !size || gap+size>length) return false;
        if (gap>pos) out.registers.push_back({regs[id-328],label,first+pos,first+gap,type});
        pos=gap+size;
    }
    if (pos<length) out.registers.push_back({regs[id-328],label,first+pos,first+length,type});
    return true;
}

void register_types(const Types &types,Layouts &layouts,Locals &out) {
    unsigned budget=2048;
    for (const auto &v:out.registers) {
        if (v.name.empty() || v.type<0x1000 || !budget || out.pointees.size()>=64) continue;
        auto [it,added]=out.pointees.try_emplace(v.type);
        if (!added) continue;
        try {
            const auto t=resolve(types,v.type);
            if (t.record) local_fields(layouts.get(types,t.record),it->second,budget);
        } catch (const InvalidPdb &) {} // one unsupported pointee cannot hide another
    }
}

// Each location record belongs only to the preceding S_LOCAL.
// Ignore nested scopes, compiler-generated symbols and aliases.
PdbTypes::Locals read_locals(const Types &types,Layouts &layouts,const Procedure &proc,const Function &fn,
                             unsigned section,U32 offset) {
    PdbTypes::Locals result;
    const auto &stream=proc.stream;
    if (proc.assembler || proc.size>UINT32_MAX-fn.entry) return {};
    const auto end=fn.entry+proc.size;
    // Optimized MSVC often places S_FRAMEPROC last, after inline sites.
    struct Candidate { std::string name; U32 id,disp,first,last; };
    std::vector<Candidate> candidates;
    auto usable=[&](View name) {
        return identifier(name) && (!fn.hidden_result || name!="sret") &&
            std::none_of(fn.parameters.begin(),fn.parameters.end(),[&](const auto &p){return p.name==name;});
    };
    auto add=[&](View name,U32 id,U32 disp,U32 first,U32 last) {
        if (!usable(name)) return;
        candidates.push_back({std::string(name),id,disp,first,last});
    };
    std::string local;
    bool registers=true;
    U32 type=0;
    unsigned budget=2048;
    for (auto p=proc.begin;p<proc.end;) {
        if (!budget-- || candidates.size()>=128) return {};
        const auto n=stream.record_size(p,proc.end);
        const auto k=stream.u16(p+2);
        if (k<0x113f || k>0x1145) local.clear();
        if (k==0x1103 || k==0x114d || k==0x115d) { // S_BLOCK32 / S_INLINESITE
            if (n<12) return {};
            const std::size_t last=stream.u32(p+8);
            if (last<p+n || last+4>proc.end || stream.u16(last+2)!=(k==0x1103 ? 6 : 0x114e)) return {};
            p=last+stream.record_size(last,proc.end);
            continue;
        }
        if (k==0x1012) { // S_FRAMEPROC
            if (result.frame || n<30) return {};
            const auto flags=stream.u32(p+26);
            // Skip dynamic frames, nonlocal transfers, handwritten
            // prologues and unwind handlers. Require local base RSP.
            if ((flags&0xdf) || ((flags>>14)&3)!=1) return {};
            result.frame=stream.u32(p+4);
            result.saved=stream.u32(p+16);
            if (!result.frame || result.frame%8 || result.frame>4096 || result.saved>64) return {};
        } else if (k==0x1111 && !proc.optimized && n>=16 && stream.u16(p+12)==335) {
            // Unoptimized Microsoft C/C++ uses S_REGREL32 directly.
            const auto symbol=stream.copy(p,n);
            add(string_at(symbol,14),dword(symbol,8),dword(symbol,4),fn.entry,end);
        } else if (k==0x113e && n>=12 && !stream.u16(p+8)) {
            const auto symbol=stream.copy(p,n);
            if (auto name=string_at(symbol,10); usable(name)) local=name;
            type=dword(symbol,4);
        } else if (!local.empty() && k==0x1144 && n==8) { // FULL_SCOPE
            add(local,type,stream.u32(p+4),fn.entry,end);
        } else if (((!local.empty() && k==0x1142 && n==16) || (registers && k==0x1141 && n>=16)) &&
                   stream.u16(p+12)==section) {
            const auto start=stream.u32(p+8);
            const auto length=stream.u16(p+14);
            if (length && start>=offset && start-offset<proc.size && length<=proc.size-(start-offset)) {
                const auto begin=fn.entry+(start-offset);
                if (k==0x1142) add(local,type,stream.u32(p+4),begin,begin+length);
                else registers=register_ranges(result,stream.copy(p,n),begin,length,local,type);
            }
        }
        p+=n;
    }
    if (registers && result.frame) register_types(types,layouts,result);
    if (result.pointees.empty()) result.registers.clear();
    unsigned field_budget=1024;
    for (const auto &v:candidates) {
        if (v.disp>=result.frame) continue;
        // A repeated source name would collapse two distinct locations
        // into one variable even when the lifetimes do not overlap.
        if (std::any_of(candidates.begin(),candidates.end(),[&](const Candidate &other) {
            return other.name==v.name && (other.disp!=v.disp || other.id!=v.id);
        })) continue;
        // Keep the whole variable as one interval, including padding.
        // A competing location must rule out a name even when its own
        // fields cannot be represented (union, bit field, unknown type).
        const auto t=resolve(types,v.id,Use::Field);
        PdbTypes::Locals::Slot slot{v.name,v.first,v.last,v.disp,t.size,{}};
        if (t.embedded) {
            try {
                const auto &layout=layouts.get(types,t.embedded);
                if (!layout.size || layout.size>result.frame-v.disp) continue;
                slot.bytes=layout.size;
                local_fields(layout,slot.fields,field_budget);
            } catch (const InvalidPdb &) {
                // Anonymous unions can have overlapping direct members.
                // Keep only the enclosing storage, not those alternatives.
                const auto tag=types.definition(t.embedded);
                if (tag.forward || !tag.size || tag.size>result.frame-v.disp) continue;
                slot.bytes=tag.size;
            }
        } else {
            if (!t.size || t.size>result.frame-v.disp || t.name.ends_with('&')) continue;
            // Local names have no raw-bit cast. Keep the storage extent
            // for overlap checks without turning an integer load into FP.
            if (!t.floating() && !t.array_columns) slot.fields.push_back({{},0,t.size,t.array_count});
        }
        result.slots.push_back(std::move(slot));
    }
    return result;
}
} // namespace

// Only consume a short, literal CodeView class specialization in a
// foreground LF_MFUNCTION. Leave general identifiers and PUBLICS alone.
std::string_view PdbTypes::template_owner(std::string_view method) {
    if (method.size()>192) return {};
    const auto left=method.find('<');
    if (left==method.npos) return {};
    const auto dtor=method.find("::~");
    const auto sep=dtor==method.npos ? method.rfind("::") : dtor;
    if (sep==method.npos || sep>96 || sep<=left+2 || method[sep-1]!='>') return {};
    const auto name=method.substr(sep+2),base=method.substr(0,left);
    if (!valid_name(base)) return {};
    const auto ns=base.rfind("::");
    const auto start=ns==base.npos ? 0 : ns+2;
    if (dtor!=method.npos) {
        if (name.substr(1)!=method.substr(start,sep-start)) return {};
    } else if (!identifier(name) || name==base.substr(start)) return {};
    const auto arg=method.substr(left+1,sep-left-2);
    if (!valid_name(arg) && (arg.size()>9 || (arg.size()>1 && arg.front()=='0') ||
                             arg.find_first_not_of("0123456789")!=arg.npos)) return {};
    return method.substr(0,sep);
}

DebugTypes::MemberOperator PdbTypes::member_operator(std::string_view name) {
    if (name.size()>256) return {};
    const auto sep=name.rfind("::");
    if (sep==name.npos) return {};
    auto op=DebugTypes::member_operator(name.substr(sep+2));
    return op.inputs && valid_name(name.substr(0,sep)) ? op : DebugTypes::MemberOperator{};
}

bool PdbTypes::valid_name(std::string_view name) {
    if (name.size()>256) return false;
    for (;;) {
        const auto sep=name.find("::");
        if (!identifier(name.substr(0,sep))) return false;
        if (sep==name.npos) return true;
        name.remove_prefix(sep+2);
    }
}

struct PdbTypes::State {
    Msf msf;
    Modules modules;
    Types types;
    Layouts layouts;
    std::mutex mutex;
    State(const Path &path,const Identity &id):msf(path,id),modules(msf,id.age),types(msf) {}

    std::optional<Procedure> procedure(const Image &image,U32 entry,DebugTypes::EntryEvidence *evidence=nullptr) {
        for (unsigned i=0;i<image.pe.sections.size();++i) {
            const auto &s=image.pe.sections[i];
            const auto extent=s.vsize ? std::min(s.vsize,s.raw_size) : s.raw_size;
            if ((s.characteristics&0x20000000) && entry>=s.rva && entry-s.rva<extent)
                return modules.find(msf,i+1,entry-s.rva,evidence);
        }
        return {};
    }
};

// Only the matching PDB can reach this reader. Keep the labels apart
// from function prototypes, especially for Rust and public-only modules.
void PdbTypes::names(const Image &image,debug::Names &out) const {
    if (!state) return;
    const auto &mods=state->modules;
    const auto &dbi=mods.dbi;
    unsigned remaining=debug::NameBudget::records;
    auto scan=[&](Stream stream,std::size_t pos,std::size_t end) {
        check(end<=stream.size);
        while (pos<end) {
            if (!remaining) {out.partial=true;return;}
            --remaining;
            const auto size=stream.record_size(pos,end);
            const auto kind=stream.u16(pos+2);
            const bool proc=kind==0x110f || kind==0x1110 || kind==0x1146 || kind==0x1147;
            const bool pub=kind==0x110e;
            const bool data=kind==0x110c || kind==0x110d;
            if ((pub || proc || data) && size<=(debug::NameBudget::spelling+40u)) {
                check(size>=(proc ? 40u : 16u));
                const auto record=stream.copy(pos,size);
                const auto section=word(record,proc ? 36 : 12);
                const auto offset=dword(record,proc ? 32 : 8);
                const auto flags=pub ? dword(record,4) : 0u;
                if (section && section<=image.pe.sections.size() && !(flags&~3u)) {
                    const auto &s=image.pe.sections[section-1];
                    const auto is_function=proc || (flags&2u);
                    const auto extent=s.vsize ? std::min(s.vsize,s.raw_size) : s.raw_size;
                    if (offset<extent && offset<=UINT32_MAX-s.rva &&
                        (!is_function || (s.characteristics&0x20000000)) &&
                        (!proc || (dword(record,16) && dword(record,16)<=extent-offset)) &&
                        (is_function || !(flags&1u))) {
                        const auto name=string_at(record,proc ? 39 : 14);
                        if (!out.add(image,s.rva+offset,is_function,name)) return;
                    }
                }
            }
            pos+=size;
        }
    };
    try {
        const auto global=dbi.u16(20);
        if (global!=0xffff) {
            const auto records=state->msf.stream(global);
            scan(records,0,records.size);
        }
        unsigned streams=0;
        for (std::size_t at=64;at<mods.end;) {
            if (++streams>debug::NameBudget::streams || !remaining || out.bytes>=debug::NameBudget::text) {
                out.partial=true; break;
            }
            check(at+64<=mods.end);
            const auto number=dbi.u16(at+34);
            const auto bytes=dbi.u32(at+36);
            if (number!=0xffff && bytes>4) {
                const auto stream=state->msf.stream(number);
                check(stream.u32(0)==4);
                scan(stream,4,bytes);
            }
            const auto next=dbi.after_string(at+64,mods.end);
            at=(dbi.after_string(next,mods.end)+3)&~std::size_t{3};
        }
    } catch (const InvalidPdb &) {out.partial=true;}
}

std::string PdbTypes::public_label(const Image &image,U32 entry) const {
    if (!state || image.at(entry,true).empty()) return {};
    try {
        const auto &modules=state->modules;
        for (unsigned i=0;i<image.pe.sections.size();++i) {
            const auto &s=image.pe.sections[i];
            const auto extent=s.vsize ? std::min(s.vsize,s.raw_size) : s.raw_size;
            if (!(s.characteristics&0x20000000) || entry<s.rva || entry-s.rva>=extent) continue;
            const auto offset=entry-s.rva;
            const auto name=modules.function_public(state->msf,i+1,offset);
            if (!name.empty()) (void)modules.owner(i+1,offset);
            return name;
        }
    } catch (const InvalidPdb &) {}
    return {};
}

std::string PdbTypes::public_only(const Image &image,U32 entry) const {
    if (!state || image.at(entry,true).empty()) return {};
    // A release object without /Zi can still contribute an S_PUB32.
    // Keep malformed or ambiguous module data distinct from absence.
    const auto name=image.export_label(entry,96);
    if (!identifier(name) || image.export_rva(name)!=entry || image.export_aliases(entry).size()!=1) return {};
    try {
        const auto &modules=state->modules;
        for (unsigned i=0;i<image.pe.sections.size();++i) {
            const auto &s=image.pe.sections[i];
            const auto extent=s.vsize ? std::min(s.vsize,s.raw_size) : s.raw_size;
            if (!(s.characteristics&0x20000000) || entry<s.rva || entry-s.rva>=extent) continue;
            const auto offset=entry-s.rva;
            const auto module=modules.module_at(i+1,offset);
            if (modules.dbi.u16(module+34)!=0xffff || modules.dbi.u32(module+36) ||
                modules.dbi.u32(module+40) || modules.dbi.u32(module+44)) return {};
            if (modules.matches_public(state->msf,i+1,offset,name)) return std::string(name);
            break;
        }
    } catch (const InvalidPdb &) {}
    return {};
}

bool PdbTypes::matches_public(const Image &image,U32 entry,View decorated,View declared) const {
    if (!state || !decorated.starts_with('?') || !decorated.ends_with('Z') || decorated.size()>256 ||
        decorated.find("?$")!=View::npos || !valid_name(declared)) return false;
    // Check each enclosing scope of an ordinary MSVC C++ name against the
    // procedure record. Never demangle, shorten or guess a template name.
    auto scope=decorated.substr(1);
    for (;;) {
        const auto split=declared.rfind("::");
        const auto part=split==View::npos ? declared : declared.substr(split+2);
        if (!scope.starts_with(part) || scope.size()<=part.size() || scope[part.size()]!='@') return false;
        scope.remove_prefix(part.size()+1);
        if (split==View::npos) break;
        declared=declared.substr(0,split);
    }
    if (!scope.starts_with('@') || scope.size()<2) return false;
    try {
        for (unsigned i=0;i<image.pe.sections.size();++i) {
            const auto &s=image.pe.sections[i];
            const auto extent=s.vsize ? std::min(s.vsize,s.raw_size) : s.raw_size;
            if (!(s.characteristics&0x20000000) || entry<s.rva || entry-s.rva>=extent) continue;
            return state->modules.matches_public(state->msf,i+1,entry-s.rva,decorated);
        }
    } catch (const InvalidPdb &) {}
    return false;
}

std::string_view PdbTypes::status_name(Status status) {
    switch (status) {
    case Status::Missing: return "missing";
    case Status::Incomplete: return "incomplete";
    case Status::Loaded: return "loaded";
    }
    return "missing";
}

PdbTypes::PdbTypes(const Image &image,const std::filesystem::path &input) {
    try {
        if (image.sysv_abi() || !image.pe.pe64 || image.pe.machine!=0x8664) return;
        const auto codeviews=read_pe_codeviews(image.bytes,image.pe);
        if (codeviews.incomplete) { status_=Status::Incomplete; return; }
        if (codeviews.entries.empty()) return;
        const auto &id=codeviews.entries.front();
        if (std::ranges::any_of(codeviews.entries,[&](const auto &record){return !same_codeview(id,record);})) {
            status_=Status::Incomplete;
            return;
        }
        if (!input.has_filename()) return;
        const auto &text=input.native();
        auto slash=[](auto c){return c=='/' || c=='\\';};
        bool extended_local=false;
#ifdef _WIN32
        // The extended prefix on a drive-letter path preserves locality.
        extended_local=text.starts_with(L"\\\\?\\") && text.size()>=7 &&
            text[5]==L':' && slash(text[6]);
#endif
        if (!extended_local && text.size()>=2 && slash(text[0]) && slash(text[1])) return;
        auto local=input;
        local.replace_extension(".pdb");
        auto try_file=[&](const Path &path) {
            if (path.empty() || path==input) return;
            std::error_code ec;
#ifdef _WIN32
            const auto probe=windows_input_path(path);
            const auto attributes=GetFileAttributesW(probe.c_str());
            if (attributes==INVALID_FILE_ATTRIBUTES || (attributes&(FILE_ATTRIBUTE_DIRECTORY|FILE_ATTRIBUTE_REPARSE_POINT)))
                return;
#else
            const auto &probe=path;
#endif
            if (!std::filesystem::is_regular_file(std::filesystem::symlink_status(probe,ec))) return;
            try {
                state=std::make_unique<State>(path,id);
                status_=Status::Loaded;
            } catch (const InvalidPdb &) {
                status_=Status::Incomplete;
            } catch (const DifferentPdb &) {} // An unrelated sibling is not a matching PDB.
        };
        try_file(local);
        if (!state) {
            auto other=sibling(input,id.path);
            if (other!=local) try_file(other);
        }
    } catch (const std::filesystem::filesystem_error &) {
        status_=Status::Incomplete;
    }
}
PdbTypes::~PdbTypes()=default;

std::vector<DebugTypes::RecordLayout> PdbTypes::record_layouts(const Image &image,U32 entry,DebugTypes::RecordFilter filter) {
    using Language=DebugTypes::RecordLanguage;
    using Binding=DebugTypes::RecordBinding;
    using Reference=DebugTypes::RecordReference;
    using Limits=DebugTypes::RecordLayoutLimits;
    std::vector<DebugTypes::RecordLayout> records;
    if (!state || !filter || image.at(entry,true).empty()) return records;
    try {
        const auto proc=state->procedure(image,entry);
        if (!proc || proc->assembler || !proc->c_arrays || proc->size>image.at(entry,true).size()) return records;
        const auto range=image.function_range(entry);
        if (range && (range->first!=entry || proc->size>range->second-entry)) return records;
        std::lock_guard lock(state->mutex);
        const auto signature=state->types.record(proc->type);
        const auto kind=word(signature,2);
        if (kind!=MemberFunction && kind!=ProcedureType) return records;
        const bool member=kind==MemberFunction;
        const unsigned cc=member ? 16 : 8;
        check(signature.size()>=(member ? 28u : 16u));
        const auto count=word(signature,cc+2);
        const auto args=state->types.record(dword(signature,cc+4));
        check(count<=Limits::declarations && word(args,2)==Arguments && dword(args,4)==count);
        const auto self=member ? dword(signature,12) : 0;
        std::vector<U32> ids;
        if (self) ids.push_back(self);
        for (unsigned i=0;i<count;++i) ids.push_back(dword(args,8+4*i));

        const auto project=[&](U32 id,View variable,Binding binding) {
            if (records.size()>=Limits::objects) return;
            try {
                auto reference=Reference::Value;
                for (unsigned depth=0;id>=0x1000 && depth<24;++depth) {
                    const auto item=state->types.record(id);
                    const auto item_kind=word(item,2);
                    if (item_kind==Modifier || item_kind==Alias) {
                        id=dword(item,4);
                        continue;
                    }
                    if (item_kind==Pointer) {
                        const auto attrs=dword(item,8);
                        check(reference==Reference::Value && ((attrs>>13)&63)==8);
                        if ((attrs&255)==0x0c) reference=Reference::Pointer;
                        else if ((attrs&255)==0x2c) reference=Reference::Reference;
                        else return;
                        id=dword(item,4);
                        continue;
                    }
                    if (item_kind!=Class && item_kind!=Structure) return;
                    const auto tag_name=tag(item).name;
                    if (tag_name.size()>=Limits::name_bytes || !filter(Language::Cpp,tag_name) ||
                        !std::ranges::all_of(tag_name,[](unsigned char c){return c>=32 && c<127;})) return;
                    const auto &layout=state->layouts.get(state->types,id);
                    if (layout.name!=tag_name || !layout.complete_list || !layout.vtables.empty() ||
                        layout.fields.empty() || layout.fields.size()>Limits::fields) return;
                    DebugTypes::RecordLayout record{layout.name,std::string(variable),layout.size,Language::Cpp,binding,
                                                    reference,DebugTypes::RecordSource::Pdb,{}};
                    for (const auto &field:layout.fields) {
                        if (!field.type.size || field.type.bit_count) return;
                        record.members.push_back({layout.name,field.offset,{field.type.name,field.name,field.type.enumeration},
                                                  layout.size,field.type.array_count,field.union_list});
                    }
                    records.push_back(std::move(record));
                    return;
                }
            } catch (const InvalidPdb &) {}
        };
        project(dword(signature,4),{},Binding::Result);
        const auto names=proc->parameters(ids,member);
        if (names.size()==ids.size())
            for (std::size_t i=0;i<ids.size();++i) project(ids[i],names[i],Binding::Parameter);
    } catch (const InvalidPdb &) {}
    return records;
}

std::string PdbTypes::alternatives(std::uint32_t list,unsigned bytes,unsigned within,unsigned bits) const {
    if (!state || !bits || bits%8 || bits>64 || within>=bytes || bits/8>bytes-within) return {};
    try {
        std::lock_guard lock(state->mutex);
        const Layout layout{state->types,list,bytes};
        DebugTypes::Choices choices;
        for (const auto &field:layout.fields)
            if (field.offset==within && field.type.size==bits/8)
                check(choices.add(field.name));
        return std::move(choices.names);
    } catch (const InvalidPdb &) { return {}; }
}

std::optional<DebugTypes::Function> PdbTypes::lookup(const Image &image,std::uint32_t entry,
                                                    DebugTypes::ReturnHint *hint,Locals *locals,
                                                    DebugTypes::EntryEvidence *evidence) {
    if (hint) *hint={};
    if (locals) *locals={};
    if (evidence) *evidence=state ? DebugTypes::EntryEvidence::Uncertain : DebugTypes::EntryEvidence::Unavailable;
    if (!state || image.at(entry,true).empty()) return {};
    try {
        if (auto selected=state->procedure(image,entry,evidence)) {
            const auto &proc=*selected;
            std::lock_guard lock(state->mutex);
            Reader reader{state->types,state->layouts};
            try {
                // Only the current body requests locals. Callee lookups
                // must still reject mixed integer and XMM prototypes.
                auto fn=reader.read(proc,entry,image,locals && hint && !image.sysv_abi());
                if (locals) {
                    const auto range=image.function_range(entry);
                    if (range && range->first==entry && range->second-entry==proc.size) {
                        try { *locals=read_locals(state->types,state->layouts,proc,fn,proc.section,proc.section_offset); }
                        catch (const InvalidPdb &) {} // locals cannot invalidate a confirmed signature
                    }
                }
                return fn;
            } catch (const InvalidPdb &) {
                if (hint && reader.result_id && !image.vectorcall_entry(entry)) {
                    const auto raw=image.export_label(entry,256);
                    if (matches_public(image,entry,raw,proc.name))
                        *hint=reader.result_hint();
                    else if (raw==proc.name && identifier(raw)) {
                        // A plain C name must agree in the export table,
                        // PROC32 and the unique S_PUB32 at this exact offset.
                        const auto result=reader.result_hint();
                        if (result.floating_bits() && state->modules.matches_public(state->msf,proc.section,proc.section_offset,raw))
                            *hint=result;
                    }
                }
                return {};
            }
        }
    } catch (const InvalidPdb &) {}
    return {};
}
} // namespace dfa::native
