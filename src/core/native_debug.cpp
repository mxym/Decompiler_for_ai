#include "native_debug.hpp"
#include "native_decode.hpp"
#include "native_image.hpp"
#include "native_unwind.hpp"
#include <array>
#include <charconv>
#include <cstring>
#include <list>
#include <map>

namespace dfa::native {
namespace {
using Bytes=std::span<const std::uint8_t>;
using U16=std::uint16_t;
using U32=std::uint32_t;
using U64=std::uint64_t;
constexpr U64 absent=UINT64_MAX;
// Keep small unindexed sections cheap. An indexed unit has a separate
// byte and operation budget, independent of the number of its DIEs.
constexpr U32 max_info=4u<<20,unit_span=32u<<20,max_ranges=131072;

// Malformed, unsupported or ambiguous metadata discards only the optional
// source view. No bytes from the input are executed, even for location forms.
struct Unavailable {};
void require(bool condition) { if (!condition) throw Unavailable{}; }

Bytes slice(Bytes data,U64 offset,U64 length) {
    require(offset<=data.size() && length<=data.size()-offset);
    return data.subspan(static_cast<std::size_t>(offset),static_cast<std::size_t>(length));
}
template<class T> T field(Bytes data,U64 offset) {
    T value;
    std::memcpy(&value,slice(data,offset,sizeof(T)).data(),sizeof(T));
    return value;
}
std::string_view text_at(Bytes data,U64 offset,std::size_t limit=97) {
    if (offset>=data.size()) return {};
    const auto *s=reinterpret_cast<const char *>(data.data()+offset);
    const auto *end=static_cast<const char *>(std::memchr(s,0,std::min<std::size_t>(limit,data.size()-offset)));
    return end ? std::string_view(s,end) : std::string_view{};
}
bool identifier(std::string_view name) {
    if (name.empty() || name.size()>96 || (name.front()>='0' && name.front()<='9')) return false;
    return std::all_of(name.begin(),name.end(),[](unsigned char c) {
        return c=='_' || (c>='a' && c<='z') || (c>='A' && c<='Z') || (c>='0' && c<='9');
    });
}

// Both supported CIEs start at CFA=RSP+8. Accept that position only
// at entry, before any prologue, if no FDE rule overrides it.
void verify_entry_cfa(Bytes rules,U32 size) {
    const auto first=std::find_if(rules.begin(),rules.end(),[](auto op){return op!=0;});
    require(first==rules.end() || (*first>0x40 && *first<0x80 && (*first&63u)<=size));
}

// MinGW .debug_frame has no sorted lookup table. Build one bounded
// per-image index on demand. A failed parse must not publish a prefix.
struct PeFrames {
    struct Range { U64 begin,end; U32 offset; };
    Bytes data;
    std::vector<Range> ranges;
    bool attempted=false;

    void index() {
        attempted=true;
        require(!data.empty() && data.size()<=128u*1024);
        std::vector<Range> rows;
        U32 cie=UINT32_MAX,records=0;
        for (U32 at=0;at<data.size();) {
            const auto size=field<U32>(data,at);
            require(++records<=4096 && size>=20 && size<=4096);
            const auto record=slice(data,at,size+4);
            const auto id=field<U32>(record,4);
            if (id==UINT32_MAX) {
                // MinGW v1, no augmentation, factors 1/-8, return column
                // 32 saved at CFA-8. The entry CFA is RSP+8.
                constexpr std::uint8_t initial[]{1,0,1,0x78,32,0x0c,7,8,0xa0,1,0,0,0,0,0,0};
                require(size==20 && std::equal(std::begin(initial),std::end(initial),record.begin()+8));
                cie=at;
            } else {
                const auto begin=field<U64>(record,8),length=field<U64>(record,16);
                require(id==cie && length && length<=UINT64_MAX-begin);
                rows.push_back({begin,begin+length,at});
            }
            at+=size+4;
        }
        std::sort(rows.begin(),rows.end(),[](const auto &a,const auto &b){return a.begin<b.begin;});
        for (std::size_t i=1;i<rows.size();++i) require(rows[i-1].end<=rows[i].begin);
        ranges=std::move(rows);
    }
    Bytes instructions(U64 begin,U32 size) {
        if (!attempted) index();
        const auto it=std::lower_bound(ranges.begin(),ranges.end(),begin,[](const auto &r,U64 pc){return r.begin<pc;});
        require(it!=ranges.end() && it->begin==begin && it->end-begin==size);
        return data.subspan(it->offset+24,field<U32>(data,it->offset)-20);
    }
    void verify_entry(U64 begin,U32 size) {
        verify_entry_cfa(instructions(begin,size),size);
    }
};

struct Sections {
    PeFrames frames;
    Bytes info,abbrev,strings,offsets,addresses,aranges,locations,legacy_locations,ranges,legacy_ranges;
    void add(std::string_view name,Bytes file,U64 offset,U64 length) {
        Bytes *dest=nullptr;
        if (name==".debug_info") dest=&info;
        else if (name==".debug_abbrev") dest=&abbrev;
        else if (name==".debug_str") dest=&strings;
        else if (name==".debug_str_offsets") dest=&offsets;
        else if (name==".debug_addr") dest=&addresses;
        else if (name==".debug_aranges") dest=&aranges;
        else if (name==".debug_loclists") dest=&locations;
        else if (name==".debug_loc") dest=&legacy_locations;
        else if (name==".debug_rnglists") dest=&ranges;
        else if (name==".debug_ranges") dest=&legacy_ranges;
        if (!dest || !length) return;
        require(dest->empty());
        *dest=slice(file,offset,length);
    }
    void elf(Bytes file) {
        const auto start=field<U64>(file,40);
        if (!start || field<U16>(file,58)!=64) return;
        const auto first=slice(file,start,64);
        U64 count=field<U16>(file,60);
        U32 names=field<U16>(file,62);
        if (!count) count=field<U64>(first,32);
        if (names==0xffff) names=field<U32>(first,40);
        if (count>max_info/64 || !names || names>=count) return;
        const auto table=slice(file,start,count*64);
        const auto header=table.subspan(names*64,64);
        if (field<U32>(header,4)!=3 || field<U64>(header,32)>max_info) return;
        const auto section_names=slice(file,field<U64>(header,24),field<U64>(header,32));
        for (U32 i=1;i<count;++i) {
            const auto row=table.subspan(i*64,64);
            if (field<U32>(row,4)!=1 || (field<U64>(row,8)&0x800)) continue;
            add(text_at(section_names,field<U32>(row,0),32),file,field<U64>(row,24),field<U64>(row,32));
        }
    }
    void pe(const Image &image) {
        if (image.dump) return;
        // GNU PE links long section names through the COFF string table.
        const auto file=image.bytes;
        const auto coff=slice(file,field<U32>(file,0x3c),24);
        const auto symbols=field<U32>(coff,12);
        if (!symbols) return;
        const auto start=symbols+U64(field<U32>(coff,16))*18;
        const auto names=slice(file,start,field<U32>(file,start));
        for (const auto &s:image.pe.sections) {
            if (!s.name.starts_with('/')) continue;
            U32 index=0;
            const auto end=s.name.data()+s.name.size();
            const auto r=std::from_chars(s.name.data()+1,end,index,10);
            if (r.ec!=std::errc{} || r.ptr!=end || index<4) continue;
            const auto name=text_at(names,index,32);
            if (name==".debug_frame") {
                if (!frames.data.empty() || !s.vsize || s.vsize>s.raw_size ||
                    U64(s.raw_offset)+s.vsize>file.size()) frames.attempted=true;
                else frames.data=file.subspan(s.raw_offset,s.vsize);
            } else add(name,file,s.raw_offset,s.vsize ? std::min(s.vsize,s.raw_size) : s.raw_size);
        }
    }
};

struct Cursor {
    Bytes data;
    Bytes take(U64 n) {
        const auto result=slice(data,0,n);
        data=data.subspan(result.size());
        return result;
    }
    U64 read(unsigned n) {
        require(n<=8);
        U64 value=0;
        std::memcpy(&value,take(n).data(),n);
        return value;
    }
    U64 leb(bool sign=false) {
        U64 value=0;
        for (unsigned shift=0;shift<64;shift+=7) {
            const auto byte=read(1);
            if (shift==63) require(byte==0 || byte==(sign ? 127u : 1u));
            value|=(byte&127)<<shift;
            if (!(byte&128)) {
                if (sign && (byte&64) && shift<57) value|=UINT64_MAX<<(shift+7);
                return value;
            }
        }
        throw Unavailable{};
    }
};

enum Tag : U16 { Array=1,Class=2,Enumeration=4,Parameter=5,Member=0x0d,Pointer=0x0f,Reference=0x10,CompileUnit=0x11,Structure=0x13,
                 Callable=0x15,Typedef=0x16,Union=0x17,Variadic=0x18,Inheritance=0x1c,Subrange=0x21,Base=0x24,Const=0x26,Subprogram=0x2e,
                 TemplateType=0x2f,TemplateValue=0x30,Local=0x34,Volatile=0x35,Restrict=0x37,Namespace=0x39,
                 GnuTemplate=0x4106,GnuTemplatePack=0x4107 };
constexpr U16 rust_language=0x1c;
enum Attr : U16 { Storage=2,Name=3,Ordering=9,ByteSize=0x0b,BitOffset=0x0c,BitSize=0x0d,LowPC=0x11,HighPC=0x12,
                  Language=0x13,ConstValue=0x1c,LowerBound=0x22,StartScope=0x2c,BitStride=0x2e,UpperBound=0x2f,
                  Origin=0x31,Artificial=0x34,Convention=0x36,Count=0x37,Location=0x38,Declaration=0x3c,
                  FrameBase=0x40,
                  Encoding=0x3e,Specification=0x47,Type=0x49,Virtuality=0x4c,ObjectPointer=0x64,DataBitOffset=0x6b,
                  Allocated=0x4e,Associated=0x4f,DataLocation=0x50,ByteStride=0x51,Rank=0x71,GnuVector=0x2107,
                  Ranges=0x55,Linkage=0x6e,StringsBase=0x72,AddressBase=0x73,RangesBase=0x74,
                  LocBase=0x8c,MipsLinkage=0x2007 };
enum Form : U16 { Addr=1,Block2=3,Block4=4,Data2=5,Data4=6,Data8=7,String=8,Block=9,Block1=10,
                  Data1=11,Flag=12,SData=13,Strp=14,UData=15,RefAddr=16,Ref1=17,Ref2=18,Ref4=19,
                  Ref8=20,RefUData=21,Indirect=22,SecOffset=23,Exprloc=24,FlagPresent=25,Strx=26,
                  Addrx=27,RefSup4=28,StrpSup=29,Data16=30,LineStrp=31,RefSig8=32,Implicit=33,
                  Loclistx=34,Rnglistx=35,RefSup8=36,Strx1=37,Strx4=40,Addrx1=41,Addrx4=44 };

struct Attribute { U16 kind,form; U64 constant; };
struct Code { U16 tag=0; bool children=false; std::vector<Attribute> attributes; };

Code read_code(Cursor &cursor) {
    const auto tag=cursor.leb(),children=cursor.read(1);
    require(tag && tag<=UINT16_MAX && children<=1);
    Code code{static_cast<U16>(tag),children!=0,{}};
    for (;;) {
        const auto kind=cursor.leb(),form=cursor.leb();
        if (!kind && !form) return code;
        require(kind && kind<=UINT16_MAX && form && form<=UINT16_MAX && code.attributes.size()<128);
        for (const auto &attr:code.attributes) require(attr.kind!=kind);
        code.attributes.push_back({static_cast<U16>(kind),static_cast<U16>(form),form==Implicit ? cursor.leb(true) : 0});
    }
}

std::vector<Code> abbreviations(Bytes data,U32 offset,U32 &budget) {
    require(offset<data.size());
    Cursor cursor{data.subspan(offset,std::min<std::size_t>(budget,data.size()-offset))};
    const auto initial=cursor.data.size();
    std::vector<Code> result;
    while (const auto id=cursor.leb()) {
        require(id<=4096);
        if (result.size()<=id) result.resize(static_cast<std::size_t>(id+1));
        require(!result[id].tag);
        result[id]=read_code(cursor);
    }
    budget-=static_cast<U32>(initial-cursor.data.size());
    return result;
}

// Internal form for one bounded DW_OP_fbreg and no other operation.
constexpr U16 FrameRelative=0xfe,VirtualBaseSlot=0xfd;
// The Itanium expression reads a signed displacement from the address
// point. Its constant is the distance to a slot, NOT a member offset.
// Admit only dup, deref, litN/constu, minus, deref, plus.
std::optional<U32> virtual_base_slot(Bytes code) {
    if (code.size()<6 || code.size()>8 || code[0]!=0x12 || code[1]!=0x06 ||
        code[code.size()-3]!=0x1c || code[code.size()-2]!=0x06 || code.back()!=0x22) return {};
    U64 distance=0;
    if (code.size()==6 && code[2]>=0x30 && code[2]<0x50) distance=code[2]-0x30;
    else if (code[2]==0x10 && code.size()>=7) {
        Cursor v{code.subspan(3,code.size()-6)};
        try { distance=v.leb(); }
        catch (const Unavailable &) {return {};}
        if (!v.data.empty()) return {};
    }
    if (distance<24 || distance>4096 || distance%8) return {};
    return static_cast<U32>(distance);
}
std::optional<U32> frame_displacement(Bytes expression) {
    if (expression.size()<2 || expression.size()>4 || expression[0]!=0x91) return {};
    Cursor offset{expression.subspan(1)};
    try {
        const auto n=offset.leb(true);
        if (offset.data.empty() && (n<4096 || n>=UINT64_MAX-8191)) return static_cast<U32>(n);
    } catch (const Unavailable &) {} // malformed optional location
    return {};
}
struct Value {
    U16 form;
    U64 value;
    bool constant() const {
        return form==Data1 || form==Data2 || form==Data4 || form==Data8 || form==SData || form==UData || form==Implicit;
    }
};
Value read_value(Cursor &cursor,Attribute attr,Bytes unit,U64 *direct=nullptr) {
    if (attr.form==Indirect) {
        const auto form=cursor.leb();
        require(form<=UINT16_MAX && form!=Indirect && form!=Implicit);
        attr.form=static_cast<U16>(form);
    }
    const auto form=attr.form;
    if (form>=Strx1 && form<=Strx4) return {Strx,cursor.read(form-Strx1+1)};
    if (form>=Addrx1 && form<=Addrx4) return {Addrx,cursor.read(form-Addrx1+1)};
    switch (form) {
    case Addr: case Data8: case Ref8: case RefSig8: case RefSup8: return {form,cursor.read(8)};
    case Data4: case Ref4: case RefAddr: case Strp: case SecOffset: case RefSup4: case StrpSup: case LineStrp:
        return {form,cursor.read(4)};
    case Data2: case Ref2: return {form,cursor.read(2)};
    case Data1: case Ref1: case Flag: return {form,cursor.read(1)};
    case SData: case UData: case RefUData: case Addrx: case Strx: case Loclistx: case Rnglistx:
        return {form,cursor.leb(form==SData)};
    case FlagPresent: return {form,1};
    case Implicit: return {form,attr.constant};
    case String: {
        const auto offset=unit.size()-cursor.data.size();
        const auto value=text_at(unit,offset,65536);
        require(value.data()!=nullptr);
        cursor.take(value.size()+1);
        return {form,offset};
    }
    case Data16: cursor.take(16); break;
    case Exprloc: {
        const auto expression=cursor.take(cursor.leb());
        // A solitary DW_OP_addr names static storage. Never interpret a
        // computed address, TLS expression or stack location as a global.
        if (direct && attr.kind==Storage && expression.size()==9 && expression[0]==3)
            *direct=field<U64>(expression,1);
        if (attr.kind==Storage)
            if (auto offset=frame_displacement(expression)) return {FrameRelative,*offset};
        if (attr.kind==Location)
            if (auto slot=virtual_base_slot(expression)) return {VirtualBaseSlot,*slot};
        return {form,expression.size()==1 ? expression[0] : absent};
    }
    case Block: cursor.take(cursor.leb()); break;
    case Block1: cursor.take(cursor.read(1)); break;
    case Block2: cursor.take(cursor.read(2)); break;
    case Block4: cursor.take(cursor.read(4)); break;
    default: throw Unavailable{};
    }
    return {form,absent};
}

struct Budget {
    U32 bytes=unit_span,operations=16u<<20,abbrev=1u<<20;
    std::size_t retained=48u<<20;
    void charge(std::size_t n) {
        require(n<=retained);
        retained-=n;
    }
    template<class T> T &append(std::vector<T> &items,T item) {
        if (items.size()==items.capacity()) {
            const auto count=items.size();
            const auto more=std::max<std::size_t>(count,16);
            require(more<=retained/sizeof(T));
            items.reserve(count+more);
            charge((items.capacity()-count)*sizeof(T));
        }
        items.push_back(item);
        return items.back();
    }
};

// All references here are CU-relative and must land on an actual DIE.
// Keep string offsets until the requested function needs its spelling.
struct Die {
    U32 index,offset,after,type=0,origin=0,size=0,location=UINT32_MAX;
    // Tag-specific values share a slot so ordinary CUs retain the same
    // per-entry footprint, even at the DIE budget.
    union { U32 object=0; U32 array_count; }; // Subprogram / Subrange
    // Subprograms use the same slots for linkage as parameters and
    // locals use for DW_AT_location. Keep the per-DIE size unchanged.
    U32 bit_offset=UINT32_MAX,bit_size=0,storage=0;
    U16 tag=0;
    std::uint8_t storage_form=0,encoding=0;
    bool invalid=false,declaration=false,absolute_bit=false;
    bool artificial:1=false,abstract_ref:1=false,has_template:1=false,stack_base:1=false,cfa_base:1=false;
    bool scoped:1=false,virtual_method:1=false,indirect:1=false,unknown_convention:1=false;
    bool unsupported_array_order:1=false,virtual_base:1=false;
    Value name{0,0};
};

// The recognized C-family languages default to index zero and row-major order.
bool c_family_array_defaults(U64 language) {
    switch (language) {
    case 0x01: case 0x02: case 0x0c: case 0x1d: case 0x2c: // C89 through C17
    case 0x04: case 0x19: case 0x1a: case 0x21: case 0x2a: case 0x2b: // C++ through C++20
        return true;
    default: return false;
    }
}

Bytes contribution(Bytes data,U64 base,unsigned width) {
    require(base>=8);
    const auto header=slice(data,base-8,8);
    const auto size=field<U32>(header,0);
    require(size>=4 && size<0xfffffff0 && field<U16>(header,4)==5 &&
            field<U16>(header,6)==(width==8 ? 8 : 0) && (size-4)%width==0);
    return slice(data,base,size-4);
}

U64 address_of(Bytes addresses,Value v) {
    if (v.form==Addr) return v.value;
    if (v.form==Addrx && v.value<addresses.size()/8) return field<U64>(addresses,8*v.value);
    return absent;
}
struct Header {
    Bytes bytes;
    U32 table;
    bool legacy;
    Header(const Sections &sections,U64 offset,U32 limit) {
        const auto length=field<U32>(sections.info,offset);
        require(length && length<0xfffffff0 && length<=limit-4);
        bytes=slice(sections.info,offset,length+4);
        const auto version=field<U16>(bytes,4);
        require(version==4 || version==5);
        legacy=version==4;
        table=field<U32>(bytes,legacy ? 6 : 8);
        if (legacy) require(field<std::uint8_t>(bytes,10)==8);
        else require(field<U16>(bytes,6)==0x0801); // DW_UT_compile, address size 8
    }
    Bytes entries() const { return bytes.subspan(legacy ? 11 : 12); }
};

// Location and range lists have the same contribution header in DWARF 5.
// Section offsets skip contributions by length, never by scanning the body.
struct Lists {
    Bytes contribution{};
    U64 base=0;
    U32 count=0,headers=256;

    Bytes at(Bytes file,U64 anchor,Value pos,bool legacy) {
        const bool indexed=pos.form==Loclistx || pos.form==Rnglistx;
        require(indexed ? (!legacy && anchor!=absent) : pos.form==SecOffset);
        if (legacy) {
            require(pos.value<file.size());
            return file.subspan(static_cast<std::size_t>(pos.value));
        }
        require(anchor==absent || anchor>=12);
        U64 start=anchor==absent ? (pos.value>=base ? base+contribution.size() : 0) : anchor-12;
        while (anchor==absent ? (pos.value<base || pos.value-base>=contribution.size()) : anchor!=base) {
            require(headers!=0);
            --headers;
            const auto header=slice(file,start,12);
            const auto length=field<U32>(header,0);
            require(length>=8 && length<0xfffffff0 && field<U16>(header,4)==5 &&
                    header[6]==8 && !header[7]);
            base=start+12;
            count=field<U32>(header,8);
            contribution=slice(file,base,length-8);
            require(count<=contribution.size()/4 && (indexed || pos.value>=base));
            start=base+contribution.size();
        }
        require(indexed ? pos.value<count : pos.value>=base);
        const auto offset=indexed ? field<U32>(contribution,4*pos.value) : pos.value-base;
        require(offset>=4ull*count && offset<contribution.size());
        return contribution.subspan(static_cast<std::size_t>(offset));
    }
};

struct ListCursor {
    Cursor cursor;
    Bytes addresses;
    U64 pc;
    bool legacy;

    static U64 plus(U64 value,U64 delta) {
        require(value!=absent && delta<=UINT64_MAX-value);
        return value+delta;
    }
    bool next(U64 &begin,U64 &end,U32 &budget,bool location) {
        auto indexed=[&] { return address_of(addresses,{Addrx,cursor.leb()}); };
        for (;;) {
            require(budget!=0);
            --budget;
            if (legacy) {
                const auto first=cursor.read(8),last=cursor.read(8);
                if (!first && !last) return false;
                if (first==UINT64_MAX) { pc=last; continue; }
                begin=plus(pc,first);
                end=plus(pc,last);
                return true;
            }
            // DW_LLE_default_location (5) has no equivalent DW_RLE.
            auto op=cursor.read(1);
            if (!location && op>=5) ++op;
            switch (op) {
            case 0: return false;
            case 1: pc=indexed(); continue;
            case 2: begin=indexed(); end=indexed(); return true;
            case 3: begin=indexed(); end=plus(begin,cursor.leb()); return true;
            case 4: begin=plus(pc,cursor.leb()); end=plus(pc,cursor.leb()); return true;
            case 6: pc=cursor.read(8); continue;
            case 7: begin=cursor.read(8); end=cursor.read(8); return true;
            case 8: begin=cursor.read(8); end=plus(begin,cursor.leb()); return true;
            default: throw Unavailable{};
            }
        }
    }
};

struct UnitContents {
    Bytes data,strings,offsets,addresses,locations;
    U64 base_pc=absent,loc_base=absent;
    U16 language=0;
    bool legacy=false,c_family_arrays=false;

    U64 address(Value v) const { return address_of(addresses,v); }
    std::string_view spelling(Value value,std::size_t limit) const {
        const auto [form,index]=value;
        if (form==String) return text_at(data,index,limit);
        if (form==Strp) return text_at(strings,index,limit);
        if (form==Strx && index<offsets.size()/4) return text_at(strings,field<U32>(offsets,4*index),limit);
        return {};
    }
    std::string_view name(const Die &die) const {return spelling(die.name,97);}
};

// Walk the entire unit, including declarations after the requested
// function. Never truncate the address index or accept an interior
// reference. Only node boundaries and function extents survive a query.
struct UnitIndex : UnitContents {
    struct Node {
        U32 offset;
        U32 after:31,has_template:1;
    };
    struct Function { U32 index:31,split:1; U32 size; U64 start,furthest; };
    std::vector<Node> nodes;
    std::vector<Code> table;
    std::vector<Function> functions;
    std::size_t retained_bytes() const {
        auto size=nodes.capacity()*sizeof(Node)+functions.capacity()*sizeof(Function)+table.capacity()*sizeof(Code);
        for (const auto &code:table) size+=code.attributes.capacity()*sizeof(Attribute);
        return size;
    }
    UnitIndex(const Sections &sections,U64 offset,Budget &budget,const Image *image=nullptr,debug::Names *names=nullptr) {
        const Header header(sections,offset,unit_span);
        data=header.bytes;
        require(data.size()<=budget.bytes);
        budget.bytes-=static_cast<U32>(data.size());
        strings=sections.strings;
        legacy=header.legacy;
        locations=legacy ? sections.legacy_locations : sections.locations;
        Cursor cursor{header.entries()};
        table=abbreviations(sections.abbrev,header.table,budget.abbrev);
        budget.charge(retained_bytes());

        Lists ranges;
        U64 anchor=absent;
        std::array<U32,64> parents{};
        unsigned depth=0;
        while (!cursor.data.empty()) {
            const auto at=static_cast<U32>(data.size()-cursor.data.size());
            const auto id=cursor.leb();
            if (!id) {
                require(depth);
                nodes[parents[--depth]].after=static_cast<U32>(nodes.size());
                if (!depth) break;
                continue;
            }
            require(id<table.size() && table[id].tag);
            const auto &code=table[id];
            require(code.attributes.size()<budget.operations);
            budget.operations-=1+static_cast<U32>(code.attributes.size());
            const auto index=static_cast<U32>(nodes.size());
            require(index ? depth!=0 : code.tag==CompileUnit && code.children);
            budget.append(nodes,{at,index+1,false});
            if (depth && (code.tag==TemplateType || code.tag==TemplateValue ||
                          code.tag==GnuTemplate || code.tag==GnuTemplatePack))
                nodes[parents[depth-1]].has_template=true;
            if (code.children) {
                require(depth<parents.size());
                parents[depth++]=index;
            }
            Value low{0,0},high{0,0},list{0,0};
            bool declaration=false;
            U64 storage=absent;
            Value label{},linked{};
            for (const auto &attr:code.attributes) {
                const auto v=read_value(cursor,attr,data,names && code.tag==Local ? &storage : nullptr);
                if (index && code.tag!=Subprogram && !(names && code.tag==Local)) continue;
                if (attr.kind==Name) label=v;
                if (attr.kind==Linkage || attr.kind==MipsLinkage) linked=v;
                switch (attr.kind) {
                case LowPC: low=v; break;
                case HighPC: high=v; break;
                case Ranges: list=v; break;
                case RangesBase:
                    if (!index && !legacy && v.form==SecOffset) anchor=v.value;
                    break;
                case Declaration: declaration=v.value!=0; break;
                case Language:
                    if (!index && v.constant() && v.value<=UINT16_MAX) {
                        language=static_cast<U16>(v.value);
                        c_family_arrays=c_family_array_defaults(v.value);
                    }
                    break;
                case StringsBase:
                    if (!index) offsets=contribution(sections.offsets,v.value,4);
                    break;
                case AddressBase:
                    if (!index) addresses=contribution(sections.addresses,v.value,8);
                    break;
                case LocBase:
                    if (!index && v.form==SecOffset) loc_base=v.value;
                    break;
                default: break;
                }
            }
            if (!index) base_pc=address(low);
            else if (image && names && !declaration && (code.tag==Subprogram || code.tag==Local)) {
                const auto pc=code.tag==Subprogram ? address(low) : storage;
                if (pc!=absent && pc) if (const auto at=image->from_va(pc)) {
                    const auto text=spelling(linked.form ? linked : label,debug::NameBudget::spelling+1);
                    if (!names->add(*image,*at,code.tag==Subprogram,text)) throw Unavailable{};
                }
            }
            if (code.tag==Subprogram && list.form && !declaration) {
                // A split subprogram has a single signature. Index its
                // pieces for overlap checks, but require a matching symbol
                // before binding any of them to an ABI entry.
                if (high.form) continue;
                const auto file=legacy ? sections.legacy_ranges : sections.ranges;
                const auto first=functions.size();
                try {
                    const auto body=ranges.at(file,anchor,list,legacy);
                    ListCursor reader{{body},addresses,low.form ? address(low) : base_pc,legacy};
                    U64 start,end;
                    while (reader.next(start,end,budget.operations,false)) {
                        require(start<=end && end!=absent && end-start<=UINT32_MAX);
                        if (start!=end)
                            budget.append(functions,{index,1,static_cast<U32>(end-start),start,0});
                    }
                } catch (const Unavailable &) {
                    // No partial list. Work and vector capacity stay
                    // charged even if one optional record is discarded.
                    functions.resize(first);
                    require(budget.operations!=0);
                }
            } else if (code.tag==Subprogram && low.form && !declaration) {
                const auto start=address(low),end=address(high);
                if (start==absent) continue;
                const auto size=high.constant() ? high.value : end!=absent && end>start ? end-start : 0;
                const auto valid=size<=UINT32_MAX && size<=UINT64_MAX-start;
                budget.append(functions,{index,0,valid ? static_cast<U32>(size) : 0,start,0});
            }
        }
        require(!depth && !nodes.empty() && cursor.data.empty());
        std::sort(functions.begin(),functions.end(),[](auto a,auto b){return a.start<b.start;});
        // A preceding function may contain several later DIEs. Store a prefix
        // maximum so a lookup can reject overlaps with one binary search.
        U64 furthest=0;
        for (auto &f:functions) {
            furthest=std::max(furthest,f.start+f.size);
            f.furthest=furthest;
        }
    }
};

// Decode only the requested function's transitive type and location
// records. References remain stable for the lifetime of this lookup.
// Repeated accesses pay the same work as the initial expansion.
struct Unit : UnitContents {
    using Function=UnitIndex::Function;
    const UnitIndex &source;
    mutable std::map<U32,Die> visible;
    mutable std::size_t work=16u<<20;
    explicit Unit(const UnitIndex &index) : UnitContents(index),source(index) {}
    void charge(std::size_t cost) const {
        require(cost<=work);
        work-=cost;
    }
    const Die &get(U32 offset) const {
        const auto &nodes=source.nodes;
        const auto it=std::lower_bound(nodes.begin(),nodes.end(),offset,[](const auto &d,U32 off){return d.offset<off;});
        require(it!=nodes.end() && it->offset==offset);
        return at(static_cast<U32>(it-nodes.begin()));
    }
    template<class F> void children(const Die &die,F visit) const {
        for (auto i=die.index+1;i<die.after;i=source.nodes[i].after) visit(at(i));
    }
    const Die &at(U32 index) const {
        require(index<source.nodes.size());
        const auto node=source.nodes[index];
        Cursor cursor{data.subspan(node.offset)};
        const auto &code=source.table[cursor.leb()];
        charge(sizeof(Die)+4*sizeof(void *)+code.attributes.size()*sizeof(Attribute));
        const auto pos=visible.lower_bound(index);
        if (pos!=visible.end() && pos->first==index) return pos->second;
        Die die{};
        die.index=index;
        die.offset=node.offset;
        die.after=node.after;
        die.tag=code.tag;
        die.has_template=node.has_template;
        {
            bool from_zero=c_family_arrays;
            if (die.tag==Subrange) die.array_count=0;
            for (const auto &attr:code.attributes) {
                const auto v=read_value(cursor,attr,data);
                const auto n=v.value;
                switch (attr.kind) {
                case Name: die.name=v; break;
                case ConstValue:
                    // Template value parameters use neither locations nor
                    // linkage names. Reuse their storage for small literals.
                    if (die.tag==TemplateValue) {
                        if (!v.constant() || n>999999999 || die.storage_form) die.invalid=true;
                        else {
                            die.storage=static_cast<U32>(n);
                            die.storage_form=Data4;
                        }
                    }
                    break;
                case Ordering:
                    if (die.tag==Array || die.tag==Subrange)
                        die.unsupported_array_order=die.tag!=Array || !v.constant() || n!=0;
                    break;
                case LowerBound:
                    if (die.tag==Subrange) from_zero=v.constant() && !n;
                    else if (die.tag==Array) die.invalid=true;
                    break;
                case UpperBound: case Count:
                    if (die.tag==Subrange) {
                        // For a zero-based dimension the upper bound is inclusive.
                        if (!v.constant() || n>UINT32_MAX || die.array_count ||
                            (attr.kind==UpperBound ? n==UINT32_MAX : !n)) die.invalid=true;
                        else die.array_count=static_cast<U32>(n+(attr.kind==UpperBound));
                    } else if (die.tag==Array) die.invalid=true;
                    break;
                case BitStride: case ByteStride: case DataLocation: case Allocated:
                case Associated: case GnuVector: case Rank:
                    if (die.tag==Array || die.tag==Subrange) die.invalid=true;
                    break;
                case Linkage: case MipsLinkage:
                    if (die.tag==Subprogram) {
                        if (!die.storage_form && n<=UINT32_MAX &&
                            (v.form==String || v.form==Strp || v.form==Strx)) {
                            die.storage=static_cast<U32>(n);
                            die.storage_form=static_cast<std::uint8_t>(v.form);
                        } else die.storage_form=UINT8_MAX;
                    }
                    break;
                case FrameBase:
                    if (die.tag==Subprogram && v.form==Exprloc) {
                        die.stack_base=n==0x57; // DW_OP_reg7
                        die.cfa_base=n==0x9c; // DW_OP_call_frame_cfa
                    }
                    break;
                case StartScope: die.scoped=true; break;
                case Storage:
                    if ((die.tag==Local || die.tag==Parameter) && v.form==FrameRelative) {
                        die.storage=static_cast<U32>(n);
                        die.storage_form=FrameRelative;
                    } else if ((die.tag==Parameter || die.tag==Local) && n<=UINT32_MAX &&
                        (v.form==Exprloc || v.form==SecOffset || (!legacy && v.form==Loclistx))) {
                        die.storage=static_cast<U32>(n);
                        die.storage_form=static_cast<std::uint8_t>(v.form);
                    }
                    break;
                case ByteSize:
                    if (v.constant() && n<=UINT32_MAX && (die.tag!=Array || n)) die.size=static_cast<U32>(n);
                    else die.invalid=true;
                    break;
                case Location:
                    if (die.location!=UINT32_MAX || (die.tag==Inheritance && die.storage)) die.invalid=true;
                    else if (v.constant() && n<UINT32_MAX) die.location=static_cast<U32>(n);
                    else if (die.tag==Inheritance && v.form==VirtualBaseSlot) die.storage=static_cast<U32>(n);
                    else die.invalid=true;
                    break;
                case Encoding:
                    if (die.tag==Enumeration && (!v.constant() || n<5 || n>8)) die.invalid=true;
                    else if (v.constant() && n<256) die.encoding=static_cast<std::uint8_t>(n);
                    break;
                case Type: case Origin: case Specification:
                    if (attr.kind==Origin) die.abstract_ref=true;
                    if (v.form<Ref1 || v.form>RefUData || !n || n>=data.size()) die.invalid=true;
                    else {
                        auto &dest=attr.kind==Type ? die.type : die.origin;
                        if (dest) die.invalid=true;
                        dest=static_cast<U32>(n);
                    }
                    break;
                case Artificial:
                    if (n && (die.tag==Parameter || die.tag==Member)) die.artificial=true;
                    else if (n) die.invalid=true;
                    break;
                case Declaration: die.declaration=n!=0; break;
                case Virtuality:
                    if (die.tag==Inheritance) {
                        if (!v.constant() || n>1) die.invalid=true;
                        else die.virtual_base=n!=0;
                    }
                    if (die.tag==Subprogram && (!v.constant() || n)) die.virtual_method=true;
                    break;
                case Convention:
                    if (die.tag==Subprogram && (!v.constant() || n!=1)) die.invalid=true;
                    // Only DW_CC_pass_by_value is compatible with the
                    // simple return below. A pointer to this type is fine
                    // even when the record itself must pass indirectly.
                    if (die.tag==Class || die.tag==Structure) {
                        if (!v.constant() || n!=5) die.indirect=true;
                        if (!v.constant() || (n!=4 && n!=5)) die.unknown_convention=true;
                    }
                    break;
                case BitOffset: case DataBitOffset:
                    if (v.constant() && n<UINT32_MAX && die.bit_offset==UINT32_MAX) {
                        die.bit_offset=static_cast<U32>(n);
                        die.absolute_bit=attr.kind==DataBitOffset;
                    } else die.invalid=true;
                    break;
                case BitSize:
                    if (v.constant() && n && n<=UINT32_MAX) die.bit_size=static_cast<U32>(n);
                    else die.invalid=true;
                    break;
                case ObjectPointer:
                    if (die.tag==Subprogram && v.form>=Ref1 && v.form<=RefUData && n && n<data.size())
                        die.object=static_cast<U32>(n);
                    else die.invalid=true;
                    break;
                default: break;
                }
            }
            if (die.tag==Subrange && !from_zero) die.invalid=true;
        }
        return visible.emplace_hint(pos,index,die)->second;
    }
};

// Only a single DW_OP_regN describes a current physical register here.
// Other expressions, including DW_OP_entry_value and fragments, leave gaps.
struct Live { U64 begin,end; U32 reg; };
struct StackLocation { U64 begin,end; U32 displacement; };
struct Locations {
    const Unit &unit;
    const Unit::Function &function;
    Lists lists{};
    U32 remaining=2048;

    std::vector<Live> ranges(const Die &die,std::vector<StackLocation> *stack=nullptr,bool xmm=false) {
        std::vector<Live> result;
        const auto limit=function.start+function.size;
        auto add=[&](U64 begin,U64 end,U32 op) {
            if (begin<end && ((op>=0x50 && op<=0x5f && op!=0x57) ||
                             (xmm && op>=0x61 && op<=0x68)))
                result.push_back({begin,end,op-0x50});
        };
        if (die.storage_form==Exprloc) {
            add(function.start,limit,die.storage);
            return result;
        }
        if (die.storage_form!=Loclistx && die.storage_form!=SecOffset) return result;
        const auto data=lists.at(unit.locations,unit.loc_base,{die.storage_form,die.storage},unit.legacy);
        ListCursor list{{data.first(std::min<std::size_t>(8192,data.size()))},unit.addresses,unit.base_pc,unit.legacy};
        U64 previous=function.start,begin,end;
        auto budget=std::min(remaining,128u);
        const auto initial=budget;
        while (list.next(begin,end,budget,true)) {
            require(begin<=end);
            const auto expression=list.cursor.take(unit.legacy ? list.cursor.read(2) : list.cursor.leb());
            if (function.split && (end<=function.start || begin>=limit)) continue;
            require(begin>=previous && end<=limit);
            previous=end;
            if (expression.size()==1) add(begin,end,expression[0]);
            else if (stack && begin<end) {
                if (auto value=frame_displacement(expression)) stack->push_back({begin,end,*value});
            }
        }
        remaining-=initial-budget;
        return result;
    }
};

// Read one indexed ELF frame only. Accept a zR CIE with signed PC-relative
// FDEs, code/data factors 1/-8, RIP saved at CFA-8 and initial CFA=RSP+8.
// A changed base register, an expression, or an unsupported rule cancels
// the entire mapping. The body checks every decoded instruction below.
Bytes elf_frame(const Image &image,U32 entry,U32 end) {
    const auto frame=plain_elf_frame(image,entry,end);
    require(frame && frame->standard_cfa);
    return frame->program;
}

void fixed_cfa(DebugTypes::Locals &out,Bytes program,U32 entry,U32 end,bool pe) {
    std::vector<DebugTypes::Locals::Cfa> rows{{entry,8}};
    Cursor rules{program};
    // All valid CFA offsets are positive. Slot zero represents the
    // empty stack, so even a failed restore reads an in-range slot.
    std::array<U32,9> saved{};
    U32 depth=0,ip=entry,cfa=8;
    while (!rules.data.empty()) {
        const auto op=rules.read(1);
        if (!op) continue;
        if ((op&0xc0)==0x40 || (op>=2 && op<=4)) {
            const auto delta=op>=0x40 ? op&63 : rules.read(1u<<(op-2));
            require(delta && delta<=end-ip);
            ip+=static_cast<U32>(delta);
        } else if ((op&0xc0)==0x80) {
            // A GPR spill must be above the local allocation. Its
            // farthest offset gives a lower bound on the pushed bytes.
            const auto distance=rules.leb();
            require((op&63)<16 && (op&63)!=7 && distance>=2 && distance<=1024);
            out.saved=std::max(out.saved,static_cast<U32>(distance-1)*8);
        } else if (pe && (op&0xc0)==0xc0) {
            require((op&63)<16 && (op&63)!=7); // restore a GPR
        } else if (op==0x0a) {
            require(depth+1<saved.size());
            saved[++depth]=cfa;
        } else if (op==0x0b || op==0x0e) {
            if (op==0x0b) {
                cfa=saved[depth];
                require(cfa!=0);
                --depth;
            } else {
                const auto value=rules.leb();
                require(value && value<=8192 && !(value%8));
                cfa=static_cast<U32>(value);
            }
            require(ip>entry && ip<end);
            if (rows.back().ip==ip) rows.back().bytes=cfa;
            else {
                require(rows.size()<512);
                rows.push_back({ip,cfa});
            }
        } else throw Unavailable{};
    }
    require(!depth);
    rows.push_back({end,0});
    out.cfa=std::move(rows);
}

std::span<const U32> argument_registers(bool sysv) {
    static constexpr U32 elf[]={5,4,1,2,8,9},win[]={2,1,8,9};
    return sysv ? std::span<const U32>(elf) : std::span<const U32>(win);
}

// Consume only explicit, length-coded scopes. A C1 or D2 within an
// identifier or parameter spelling is not a constructor/destructor tag.
std::size_t lifetime_marker(std::string_view raw,std::string_view owner,char kind,
                            std::string_view specialization={}) {
    if (!raw.starts_with("_ZN") || raw.size()>256 || owner.empty() ||
        raw.find_first_not_of("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_")!=raw.npos)
        return raw.npos;
    auto tail=raw.substr(3);
    unsigned depth=0;
    std::string_view leaf;
    while (!tail.empty() && tail[0]>='1' && tail[0]<='9') {
        unsigned length;
        const auto parsed=std::from_chars(tail.data(),tail.data()+tail.size(),length);
        if (parsed.ec!=std::errc{} || ++depth>16) return raw.npos;
        tail.remove_prefix(parsed.ptr-tail.data());
        if (length>tail.size()) return raw.npos;
        leaf=tail.substr(0,length);
        if (!identifier(leaf)) return raw.npos;
        tail.remove_prefix(length);
    }
    if (!tail.starts_with(specialization)) return raw.npos;
    tail.remove_prefix(specialization.size());
    if (leaf!=owner || tail.size()<4 || tail[0]!=kind || tail[2]!='E' ||
        (tail[1]!='1' && tail[1]!='2') || (kind=='D' && tail.substr(3)!="v")) return raw.npos;
    return raw.size()-tail.size()+1;
}

struct Builder {
    struct FieldType {
        std::string spelling;
        U32 bytes=0,embedded=0,array_count=0,union_id=0,array_columns=0;
        std::string enumeration{};
        bool floating() const { return spelling=="f32" || spelling=="f64"; }
    };
    struct Record {
        std::string name;
        U32 offset,bytes;
        bool nested;
        bool operator==(const Record &) const=default;
    };
    struct Layout {
        const std::uint8_t *unit=nullptr;
        std::size_t roots=0;
        U32 examined=0,floating=0,matrices=0;
        std::vector<Record> records;
        std::vector<DebugTypes::Member> members;
        std::vector<DebugTypes::Function::VTable> vtables;
        std::size_t cost=0;
    };
    struct LocalLayout {
        const std::uint8_t *unit=nullptr;
        Record root{};
        std::vector<DebugTypes::Locals::Field> fields;
        std::size_t cost=0;
    };
    // Per image, keyed by the CU bytes in the immutable debug section.
    // Parsed units can be evicted. Slots own all strings and keep at most
    // 24 records and 256+128 members, or 256 non-floating local fields.
    struct Layouts {
        std::array<Layout,16> prototypes;
        std::array<LocalLayout,16> locals;
    };
    const Unit &unit;
    Layouts &layouts;
    std::vector<Record> records;
    DebugTypes::Function result;
    std::array<U32,8> enclosing{};
    U32 examined=0;
    // Count accepted fields, never individual array elements. Additional
    // leaves must not displace ordinary fields or stop the next record.
    static constexpr U32 ordinary_limit=256,extra_limit=128;
    U32 floating_members=0,matrix_members=0;
    std::size_t member_start=0;
    bool register_inputs=false,win64_inputs=false,packed_float=false;
    bool checked_win64=false,sysv_stack=false;
    bool input_conflict=false;
    std::size_t lifetime=std::string_view::npos;
    bool generic_lifetime=false;
    U32 template_parameter=0;
    bool record_layout_projection=false;
    bool members_full() const {
        return result.members.size()>=ordinary_limit+floating_members+matrix_members;
    }
    static bool record_name(std::string_view name) {
        if (!identifier(name)) return false;
        for (auto reserved:{"void","fn","bool","u8","i8","u16","i16","u32","i32","u64","i64","f32","f64",
                            "bits8","bits16","bits32","bits64"})
            if (name==reserved) return false;
        return true;
    }

    // The literal specialization and its direct template parameter DIE
    // must agree. Its data layout always comes from the receiver's DIE.
    void verify_template(const Die &record,std::string_view name) {
        const auto left=name.find('<');
        require(left!=name.npos && name.ends_with('>') && identifier(name.substr(0,left)) &&
                !record.declaration && record.size && record.tag!=Union);
        const auto arg=name.substr(left+1,name.size()-left-2);
        unit.children(record,[&](const Die &p) {
            require(++examined<=4096 && p.tag!=GnuTemplate && p.tag!=GnuTemplatePack);
            if (p.tag!=TemplateType && p.tag!=TemplateValue) return;
            require(!template_parameter && !p.invalid && !p.declaration);
            const auto &target=unit.get(p.type);
            require(!target.invalid);
            if (p.tag==TemplateType) {
                require(identifier(arg) && unit.name(target)==arg &&
                        (target.tag==Base || target.tag==Class || target.tag==Structure ||
                         target.tag==Enumeration || target.tag==Typedef));
            } else {
                require(target.tag==Base && (target.size==4 || target.size==8) &&
                        (target.encoding==5 || target.encoding==7) && p.storage_form==Data4);
                const auto literal=std::to_string(p.storage);
                // Clang can preserve an unsigned int suffix in DW_AT_name.
                require(arg==literal || (target.encoding==7 && target.size==4 && arg==literal+"U"));
            }
            template_parameter=p.offset;
        });
        require(template_parameter);
    }
    // The ordinary template receiver check above ties the spelling to
    // one direct argument DIE. A D1/D2 pair additionally needs its exact
    // encoded argument, with no substitutions or nested names.
    std::string lifetime_specialization() const {
        const auto &p=unit.get(template_parameter);
        const auto &target=unit.get(p.type);
        const auto name=unit.name(target);
        if (p.tag==TemplateValue) {
            require(target.size==4 && ((target.encoding==5 && name=="int" && p.storage<=INT32_MAX) ||
                                       (target.encoding==7 && name=="unsigned int")));
            return std::string(target.encoding==5 ? "ILi" : "ILj")+std::to_string(p.storage)+"EE";
        }
        require((target.tag==Class || target.tag==Structure) && !target.has_template);
        return "I"+std::to_string(name.size())+std::string(name)+"E";
    }
    FieldType type(U32 offset,unsigned level=0,bool parameter=false,bool result_type=false,
                   bool matrix_member=false) {
        if (!offset) return {};
        unsigned pointers=0;
        U32 array_count=0,array_bytes=0,array_columns=0;
        const Die *enumeration=nullptr;
        bool reference=false;
        const auto pointer=[&](std::string_view spelling) -> FieldType {
            return {std::string(spelling)+std::string(pointers,'*'),8};
        };
        std::string_view alias;
        for (unsigned depth=0;depth<24;++depth) {
            const auto &die=unit.get(offset);
            if (die.invalid || die.bit_size || die.bit_offset!=UINT32_MAX) return {};
            if (die.declaration && die.tag!=Structure && die.tag!=Class && die.tag!=Union) return {};
            if ((array_count || enumeration) && die.tag!=Base && die.tag!=Typedef && die.tag!=Const &&
                die.tag!=Volatile && die.tag!=Restrict && die.tag!=Enumeration) return {};
            switch (die.tag) {
            case Typedef:
                if (alias.empty()) alias=unit.name(die);
                break;
            case Const: case Volatile: case Restrict: break;
            case Enumeration:
                // Follow the explicit underlying type, including typedefs.
                // No enumerator can be selected from a storage access.
                if (enumeration || !die.type || !die.size || reference) return {};
                enumeration=&die;
                break;
            case Array: {
                // Only a contained scalar field may add a second dimension.
                // Never infer rank or ordering from a byte displacement.
                const auto index=die.index;
                const bool matrix=matrix_member && die.after==index+3;
                if (!level || pointers || reference || (!matrix && die.after!=index+2) ||
                    (matrix && (!unit.c_family_arrays || die.unsupported_array_order))) return {};
                const auto extent=[&](U32 i) -> U32 {
                    const auto &range=unit.at(i);
                    if (range.tag!=Subrange || range.invalid || range.declaration || range.bit_size ||
                        range.bit_offset!=UINT32_MAX ||
                        (matrix && (range.after!=i+1 || range.unsupported_array_order))) return 0;
                    return range.array_count;
                };
                array_count=extent(index+1);
                if (!array_count) return {};
                if (matrix) {
                    array_columns=extent(index+2);
                    if (!array_columns || array_count>UINT32_MAX/array_columns) return {};
                    array_count*=array_columns;
                }
                array_bytes=die.size;
                break;
            }
            case Reference:
                // A record reference occupies one address slot. For a
                // member, require a concrete position in its record layout.
                if ((!parameter && !level) || reference || pointers || (die.size && die.size!=8)) return {};
                reference=true;
                alias={};
                break;
            case Pointer:
                if (reference || ++pointers>8 || (die.size && die.size!=8)) return {};
                alias={};
                break;
            case Callable:
                // Describe only the pointer slot. The callback prototype is
                // not evidence of a target or the arguments at an indirect call.
                return pointers ? pointer("fn") : FieldType{};
            case Base: {
                if (reference || !(die.size==1 || die.size==2 || die.size==4 || die.size==8)) return {};
                const auto boolean=die.encoding==2 && die.size==1;
                const auto sign=die.encoding==5 || die.encoding==6;
                // A floating member has a known extent without implying an
                // integer ABI slot for a floating argument or result.
                const auto fp=(level || pointers || ((parameter || result_type) && (register_inputs || win64_inputs))) &&
                              !enumeration && die.encoding==4 && (die.size==4 || die.size==8);
                if (!boolean && !sign && !fp && die.encoding!=7 && die.encoding!=8) return {};
                if (enumeration) {
                    const auto e=enumeration->encoding;
                    if (boolean || enumeration->size!=die.size || (e && (e<=6)!=sign)) return {};
                }
                auto spelling=boolean ? std::string("bool") : (fp ? "f" : sign ? "i" : "u")+std::to_string(8*die.size);
                if (pointers) return pointer(spelling);
                if (array_count) {
                    const U64 bytes=U64(array_count)*die.size;
                    if (bytes>UINT32_MAX || (array_bytes && array_bytes!=bytes) ||
                        (array_columns && (fp || enumeration))) return {};
                    return {std::move(spelling),static_cast<U32>(bytes),0,array_count,0,array_columns};
                }
                FieldType field{std::move(spelling),die.size};
                if (enumeration) {
                    const auto name=unit.name(*enumeration);
                    if (record_name(name)) field.enumeration=name;
                }
                return field;
            }
            case Structure: case Class: case Union: {
                if (reference && die.tag==Union) return {};
                if (!pointers && !reference) {
                    // Only named members can contain a by-value record. A
                    // by-value function argument could use several ABI slots.
                    if (!level || !die.size || die.declaration) return {};
                    if (die.tag==Union) {
                        // The byte extent identifies the union's storage,
                        // including accesses to only part of it. No active
                        // variant can be determined from a load or store.
                        if (die.size<=(1u<<20))
                            return {"bits"+std::to_string(8*die.size),die.size,0,0,offset};
                        return {{},die.size};
                    }
                    return {{},die.size,offset};
                }
                if (!die.size && !die.declaration) return {};
                auto name=unit.name(die);
                if (name.empty() && !die.name.form) name=alias; // typedef of an anonymous record
                // Keep record spellings disjoint from normalized scalar pointers.
                if (!record_name(name)) {
                    if (!(register_inputs || win64_inputs) || !parameter || pointers!=1 || !die.has_template) return {};
                    if (!result.template_receiver) {
                        require(result.parameters.empty() && records.empty());
                        verify_template(die,name);
                        result.template_receiver=true;
                    } else require(!records.empty() && records.front().offset==offset);
                }
                if (pointers>1) return pointer(name); // never bind a layout directly to T**
                const auto existing=std::find_if(records.begin(),records.end(),[&](const auto &r){return r.name==name;});
                if (existing==records.end()) {
                    if (level>1 || records.size()>=24) return {};
                    records.push_back({std::string(name),offset,die.size,level!=0});
                } else if (existing->offset!=offset) {
                    // Templated owners can declare distinct nested records
                    // with the same short name. Never bind this pointer to
                    // another DIE's layout. Its extent is still known.
                    require(level && (pointers || reference));
                    return {{},8};
                }
                return reference ? FieldType{std::string(name)+"&",8} : pointer(name);
            }
            default: return {};
            }
            if (!die.type) {
                if (pointers && (die.tag==Pointer || die.tag==Const || die.tag==Volatile))
                    return pointer("void");
                return {};
            }
            offset=die.type;
        }
        throw Unavailable{};
    }
    const Die &origin(const Die &die) const {
        const auto &source=die.origin ? unit.get(die.origin) : die;
        require(!die.invalid && !source.invalid && source.tag==die.tag);
        require(!die.type || !source.type || die.type==source.type);
        if (!source.origin) return source;
        // GCC can put the name and result type on a class/namespace
        // declaration reached through an intermediate abstract instance.
        require(die.tag==Subprogram);
        const auto &declaration=unit.get(source.origin);
        require(declaration.tag==Subprogram && declaration.declaration && !declaration.invalid && !declaration.origin);
        require(!source.name.form || unit.name(source)==unit.name(declaration));
        require((!source.type || source.type==declaration.type) && (!die.type || die.type==declaration.type));
        return declaration;
    }
    std::optional<std::string> linkage(const Die &function,std::string_view name,bool result_only=false) const {
        // origin() has already validated these subprogram references.
        // A concrete body, abstract instance and declaration must agree.
        std::string_view raw;
        unsigned depth=0;
        for (auto *die=&function;;die=&unit.get(die->origin)) {
            if (++depth>3 || (die->has_template && !result_only) ||
                (die->name.form && unit.spelling(die->name,257)!=name)) return std::string{};
            if (die->storage_form) {
                const auto text=unit.spelling({die->storage_form,die->storage},257);
                if (text.empty() || (!raw.empty() && raw!=text)) return std::string{};
                raw=text;
            }
            if (!die->origin) break;
        }
        if (raw.empty() || raw==name) return std::nullopt;
        if (raw.size()<4 || !raw.starts_with("_Z") ||
            std::string_view("NL123456789").find(raw[2])==raw.npos ||
            raw.find_first_not_of("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_")!=raw.npos)
            return std::string{};
        return std::string(raw);
    }
    void bind_lifetime(const Die &function,const Record &record) {
        const auto &source=origin(function);
        const std::string_view name=result.result.name;
        result.destructor=name.starts_with('~');
        result.constructor=!result.destructor;
        const auto owner=std::string_view(record.name).substr(0,record.name.find('<'));
        require(!result.template_receiver || (result.destructor && template_parameter));
        require((register_inputs || win64_inputs) && function.object && source.declaration &&
                result.result.type=="void" && identifier(owner) &&
                name.substr(result.destructor ? 1 : 0)==owner);
        bool declared=false;
        unit.children(unit.get(record.offset),[&](const Die &d) {
            require(++examined<=4096);
            declared|=d.offset==source.offset;
        });
        require(declared);
        std::string_view raw;
        for (auto *die=&function;;die=&unit.get(die->origin)) {
            require(!die->type && !die->has_template && (!die->name.form || unit.name(*die)==name));
            if (die->storage_form) {
                const auto text=unit.spelling({die->storage_form,die->storage},257);
                if (raw.empty()) {
                    // C1/C2 and D1/D2 are concrete variants. Never treat
                    // a deleting destructor (D0) as an ordinary one.
                    require(!die->declaration);
                    lifetime=lifetime_marker(text,owner,result.destructor ? 'D' : 'C',
                                             result.template_receiver ? lifetime_specialization() : std::string{});
                    require(lifetime!=text.npos);
                    raw=text;
                } else if (raw!=text) {
                    // GCC's class declaration may carry the abstract C4/D4.
                    require(die==&source && text.size()==raw.size() && text[lifetime]=='4' &&
                            raw.substr(0,lifetime)==text.substr(0,lifetime) &&
                            raw.substr(lifetime+1)==text.substr(lifetime+1));
                    generic_lifetime=true;
                }
            }
            if (!die->origin) break;
        }
        require(!raw.empty());
        result.linkage=std::string(raw);
    }
    DebugTypes::ReturnHint result_hint(const Die &function,const Image &image,U32 entry) {
        using Kind=DebugTypes::ReturnHint::Kind;
        const auto &source=origin(function);
        const auto name=unit.spelling(function.name.form ? function.name : source.name,257);
        if (result.constructor || name.empty() || name.starts_with('~') ||
            !std::all_of(name.begin(),name.end(),[](unsigned char c){return c>=32 && c<127;}))
            return {};
        // Only a unique symbol at this exact address can corroborate an
        // incomplete declaration. A hidden clone may share its linkage name.
        const auto raw=linkage(function,name,true);
        // C linkage can omit DW_AT_linkage_name. For a scalar floating
        // result only, require the exact plain name at this unique address.
        if ((raw ? raw->empty() : !identifier(name)) ||
            image.export_label(entry,256)!=(raw ? std::string_view(*raw) : name) ||
            (!image.sysv_abi() && image.vectorcall_entry(entry))) return {};
        U32 ref=function.type ? function.type : source.type;
        if (!ref) {
            if (!raw || lifetime_marker(*raw,name,'C')!=raw->npos) return {};
            return {Kind::Void,0};
        }
        for (unsigned depth=0;depth<24;++depth) {
            const auto &t=unit.get(ref);
            if (t.invalid || t.declaration || t.bit_size || t.bit_offset!=UINT32_MAX) return {};
            if (t.tag==Typedef || t.tag==Const || t.tag==Volatile || t.tag==Restrict) {
                if (!t.type) return {};
                ref=t.type;
                continue;
            }
            if (t.tag==Base && t.encoding==4 && (t.size==4 || t.size==8)) return {Kind::Float,t.size*8};
            if (!raw) return {};
            if (t.tag==Pointer || t.tag==Reference) {
                if ((t.size && t.size!=8) || (!t.type && t.tag==Reference)) return {};
                if (t.type) {
                    const auto &target=unit.get(t.type);
                    if (target.invalid || t.type==ref ||
                        (target.tag!=Base && target.tag!=Structure && target.tag!=Class && target.tag!=Union &&
                         target.tag!=Typedef && target.tag!=Const && target.tag!=Volatile && target.tag!=Restrict &&
                         target.tag!=Pointer && target.tag!=Callable && target.tag!=Enumeration && target.tag!=Array))
                        return {};
                }
                return {t.tag==Reference ? Kind::Reference : Kind::Pointer,64};
            }
            if (t.tag!=Base && t.tag!=Enumeration) return {};
            const auto integer=type(ref);
            if (!integer.bytes) return {};
            if (integer.spelling=="bool") return {Kind::Boolean,8};
            return {integer.spelling.starts_with("i") ? Kind::Signed : Kind::Unsigned,integer.bytes*8};
        }
        return {};
    }
    // A nested iterator typedef can name the same concrete record as
    // the receiver. Compare their actual DIE identities, never names alone.
    const Die &unalias(U32 ref,U32 bytes=0) const {
        auto *die=&unit.get(ref);
        for (unsigned depth=0;depth<8 && (die->tag==Typedef || die->tag==Const);++depth) {
            if (die->invalid || !die->type || die->declaration || die->bit_size ||
                die->bit_offset!=UINT32_MAX || (die->size && die->size!=bytes)) break;
            die=&unit.get(die->type);
        }
        return *die;
    }
    // A complete data pointer, or two like 32-bit scalars on Win64.
    // Neither layout alone establishes where the object was returned.
    DebugTypes::Variable small_result(const Die &record,std::string_view function) {
        const auto name=unit.name(record);
        require(!record.invalid && !record.declaration && !record.indirect && !record.has_template &&
                record.size==8 && !record.bit_size && record.bit_offset==UINT32_MAX &&
                record_name(name) && name!=function);
        std::string_view low,high,kind;
        unit.children(record,[&](const Die &child) {
            require(++examined<=4096);
            if (child.tag==Typedef || (!win64_inputs && child.tag==Subprogram && !child.virtual_method)) return;
            require(!child.invalid);
            const auto field=unit.name(child);
            if (child.tag==Subprogram) {
                require(win64_inputs && !child.virtual_method);
                // A copy/move constructor or destructor could require a
                // hidden object even when the whole layout fits into RAX.
                require(!field.empty() && field.front()!='~');
                if (field==name) {
                    unit.children(child,[&](const Die &arg) {
                        require(++examined<=4096 && arg.tag==Parameter && !arg.invalid);
                        const auto &type=unit.get(arg.type);
                        require(!type.invalid && (type.tag==Pointer || (!arg.artificial && type.tag==Base)));
                    });
                }
                return;
            }
            require(child.tag==Member && result.result_member.empty() && !child.artificial && !child.declaration &&
                    identifier(field) && !child.bit_size && child.bit_offset==UINT32_MAX);
            const auto &type=unit.get(child.type);
            if (type.tag==Pointer) {
                require(low.empty() && high.empty() && !child.location && (!child.size || child.size==8) &&
                        !type.invalid && !type.declaration && !type.bit_size && type.bit_offset==UINT32_MAX &&
                        (!type.size || type.size==8));
                const auto &target=unit.get(type.type);
                require((target.tag==Structure || target.tag==Class) && !target.invalid && target.size &&
                        !target.declaration && identifier(unit.name(target)));
                result.result_member=field;
                return;
            }
            require(win64_inputs && (child.location==0 || child.location==4) && (!child.size || child.size==4));
            auto &lane=child.location ? high : low;
            require(lane.empty());
            lane=field;
            const auto &base=unalias(child.type,4);
            require(base.tag==Base && !base.invalid && !base.declaration && !base.bit_size &&
                    base.bit_offset==UINT32_MAX && base.size==4 &&
                    (base.encoding==4 || base.encoding==5 || base.encoding==7));
            const std::string_view value=base.encoding==4 ? "f32" : base.encoding==5 ? "i32" : "u32";
            require(kind.empty() || kind==value);
            kind=value;
        });
        if (result.result_member.empty()) {
            require(!low.empty() && !high.empty() && low!=high);
            packed_float=kind=="f32";
            result.packed_result=std::string(kind)+"{"+std::string(low)+","+std::string(high)+"}";
        }
        return {std::string(name),std::string(function)};
    }
    DebugTypes::Variable variable(const Die &die,bool allow_unnamed=false) {
        const auto &source=origin(die);
        const auto name=unit.name(die.name.form ? die : source);
        const auto op=die.tag==Subprogram && (register_inputs || win64_inputs) ?
            DebugTypes::member_operator(name) : DebugTypes::MemberOperator{};
        const bool destructor=die.tag==Subprogram && (register_inputs || win64_inputs) &&
                              name.starts_with('~') && identifier(name.substr(1));
        require(identifier(name) || op.inputs || destructor ||
                (allow_unnamed && !die.name.form && !source.name.form));
        const auto ref=die.type ? die.type : source.type;
        if (!ref && die.tag==Subprogram) return {"void",std::string(name)};
        if ((register_inputs || win64_inputs) && die.tag==Subprogram) {
            const auto &record=unalias(ref);
            if (record.tag==Class || record.tag==Structure) {
                if (record.size<=(win64_inputs ? 8u : 16u)) return small_result(record,name);
                const auto spelling=unit.name(record);
                require(!record.invalid && !record.declaration && !record.unknown_convention && !record.has_template &&
                        record.size<=(1u<<20) && !record.bit_size && record.bit_offset==UINT32_MAX &&
                        record_name(spelling) && spelling!=name && name!="sret" && spelling!="sret");
                // Verify the layout and the shifted register sequence
                // below before exposing this as an indirect result.
                require(records.empty());
                records.push_back({std::string(spelling),record.offset,record.size,false});
                result.hidden_result=true;
                return {std::string(spelling),std::string(name)};
            }
        }
        const auto value=type(ref,0,die.tag==Parameter || op.self_reference,die.tag==Subprogram);
        require(value.bytes!=0);
        return {value.spelling,std::string(name),value.enumeration};
    }
    bool vtable_slot(const Die &owner,const Die &member) const {
        const auto name=unit.name(member);
        if (member.location || (member.size && member.size!=8) || member.bit_size || member.bit_offset!=UINT32_MAX ||
            !(name.starts_with("_vptr.") || name.starts_with("_vptr$")) ||
            name.size()<=6 || name.substr(6)!=unit.name(owner)) return false;
        const auto &ptr=unit.get(member.type);
        if (ptr.invalid || ptr.tag!=Pointer || (ptr.size && ptr.size!=8)) return false;
        const auto &slot=unit.get(ptr.type);
        return !slot.invalid && slot.tag==Pointer && (!slot.size || slot.size==8) &&
               unit.get(slot.type).tag==Callable;
    }
    struct Occupied { U64 bits=0; bool virtual_tail=false; };
    Occupied members(const Record &record,const Die &die,U32 base,unsigned depth,const std::string &prefix,
                     std::vector<DebugTypes::Locals::Field> *fields=nullptr) {
        if (die.declaration || die.tag==Union) return {}; // opaque pointer, no layout to apply
        for (unsigned i=0;i<depth;++i) require(enclosing[i]!=die.offset);
        enclosing[depth]=die.offset;
        U64 end_bit=0;
        bool fixed_base=false,virtual_tail=false,member_seen=false;
        unsigned bases=0;
        std::vector<U32> parents;
        const auto first=result.members.size();
        // Base classes and embedded objects append to the same record.
        // Find its first field once for all the path comparisons.
        if (!depth) {
            member_start=first;
            while (member_start && result.members[member_start-1].record==record.name) --member_start;
        }
        auto inherited=first;
        const auto visit=[&](const Die &child) {
            require(++examined<=4096);
            if (child.tag==Inheritance) {
                require(!member_seen && !child.invalid && !child.declaration && depth+1<enclosing.size());
                if (parents.empty()) {
                    unit.children(die,[&](const Die &c){bases+=c.tag==Inheritance;});
                    require(bases && bases<=256);
                    parents.reserve(bases);
                }
                const auto &parent=unit.get(child.type);
                require((parent.tag==Class || parent.tag==Structure) && !parent.invalid && parent.offset!=die.offset &&
                        !parent.declaration && parent.size && parent.size<=die.size &&
                        std::find(parents.begin(),parents.end(),parent.offset)==parents.end());
                parents.push_back(parent.offset);
                if (child.virtual_base) {
                    // The shared tail may appear only once in the complete
                    // object. Keep its access dynamic. Inline fields from
                    // each fixed subobject are independently addressable.
                    require(child.storage && child.location==UINT32_MAX);
                    virtual_tail=true;
                    return;
                }
                require(!child.storage && child.location<=die.size && (fixed_base || !child.location) &&
                        8ull*child.location>=end_bit);
                fixed_base=true;
                std::string qualifier;
                if (bases>1 && !record_layout_projection) {
                    const auto owner=unit.name(parent);
                    require(record_name(owner) && prefix.size()+owner.size()+1<=96);
                    qualifier=prefix+std::string(owner)+".";
                }
                const auto used=members(record,parent,base+child.location,depth+1,
                                        qualifier.empty() ? prefix : qualifier,fields);
                inherited=result.members.size();
                // sizeof(parent) includes its own virtual bases, which
                // move in a more-derived object. Only the occupied prefix
                // can be reserved in that case. An empty marker uses none.
                const auto width=used.virtual_tail || (!used.bits && parent.size==1) ?
                                 used.bits : 8ull*parent.size;
                require(width<=8ull*(die.size-child.location));
                end_bit=8ull*child.location+width;
                virtual_tail|=used.virtual_tail;
                return;
            }
            // A derived declaration can hide an inherited field, including
            // an embedded record's entire dotted path.
            if (inherited!=first && child.name.form) {
                const auto name=unit.name(child);
                for (auto i=first;i<inherited;++i) {
                    auto path=std::string_view(result.members[i].field.name);
                    require(path.starts_with(prefix));
                    path.remove_prefix(prefix.size());
                    if (path.starts_with(name)) require(path.size()>name.size() && path[name.size()]!='.');
                }
            }
            if (child.tag!=Member || child.declaration) return;
            member_seen=true;
            require(!child.invalid);
            if (child.artificial) {
                require(!record_layout_projection);
                // GCC and Clang describe the vptr as an artificial pointer
                // to a function-pointer slot. Never render it as a user field.
                require(!end_bit && die.size>=8 && vtable_slot(die,child));
                const auto owner=unit.name(die);
                if (!fields && record_name(owner) && result.vtables.size()<ordinary_limit) {
                    require(base<=record.bytes && 8<=record.bytes-base);
                    result.vtables.push_back({record.name,std::string(owner),base});
                }
                end_bit=64;
                return;
            }
            // DW_AT_data_bit_offset counts from the start of the
            // enclosing record. Legacy DW_AT_bit_offset starts at the
            // high end of its storage unit on little-endian x86-64.
            if (child.bit_size || child.bit_offset!=UINT32_MAX) {
                require(!record_layout_projection);
                require(child.bit_size && child.bit_offset!=UINT32_MAX);
                U64 begin=child.bit_offset;
                const auto value=child.type ? type(child.type,2) : FieldType{};
                const auto bytes=child.size ? child.size : value.bytes;
                if (!child.absolute_bit) {
                    require(child.location<die.size && bytes<=die.size-child.location &&
                            begin+child.bit_size<=8ull*bytes);
                    begin=8ull*(child.location+U64(bytes))-begin-child.bit_size;
                } else if (child.location!=UINT32_MAX) {
                    require(child.location<die.size && begin>=8ull*child.location &&
                            begin+child.bit_size<=8ull*(U64(child.location)+bytes));
                }
                require(begin>=end_bit && begin+child.bit_size<=8ull*die.size);
                end_bit=begin+child.bit_size;
                if (fields || members_full() || value.array_count || value.embedded || value.union_id ||
                    !value.bytes || value.bytes>8 || value.floating() || child.bit_size>8*value.bytes ||
                    value.spelling.empty() || value.spelling.ends_with('*') || value.spelling.ends_with('&'))
                    return;
                const auto name=unit.name(child);
                if (!identifier(name) || prefix.size()+name.size()>96) return;
                const auto path=prefix+std::string(name);
                for (auto i=member_start;i<result.members.size();++i)
                    require(result.members[i].field.name!=path);
                result.members.push_back({record.name,base+static_cast<U32>(begin/8),{value.spelling,path},
                                          record.bytes,0,0,0,0,static_cast<unsigned>(begin%8),child.bit_size});
                return;
            }
            require(8ull*child.location>=end_bit && child.location<=die.size);
            // Locals still have a one-dimensional-only field representation.
            const auto value=type(child.type,record.nested ? 2 : 1,false,false,!fields);
            if (record_layout_projection) {
                if (!value.bytes && child.type) {
                    const auto &zero=unalias(child.type);
                    if (unit.language==rust_language && (zero.tag==Class || zero.tag==Structure) &&
                        !zero.size && !zero.invalid && !zero.declaration) {
                        unit.children(zero,[&](const Die &item) {require(item.tag!=Member && item.tag!=Inheritance);});
                        return;
                    }
                }
                require(value.bytes && (!child.size || child.size==value.bytes) &&
                        (value.embedded || !value.spelling.empty()));
            }
            // A flexible trailing array can start at sizeof(record). It
            // provides no elements, but earlier members remain usable.
            if (child.location==die.size && child.after==die.after && !value.bytes &&
                child.type && unit.get(child.type).tag==Array) return;
            require(child.location<die.size);
            require(value.bytes<=die.size-child.location);
            end_bit=8ull*(child.location+std::max(1u,value.bytes));
            if (!value.bytes || members_full() || (value.floating() && floating_members>=extra_limit) ||
                (value.array_columns && matrix_members>=extra_limit)) return;
            if ((value.array_count || value.floating()) && child.size && child.size!=value.bytes) return;
            auto name=unit.name(child);
            if (record_layout_projection && !child.name.form && value.union_id) name="<anonymous union>";
            if (record_layout_projection) require(!name.empty() && (!value.embedded || depth+1<enclosing.size()));
            if ((!identifier(name) && !(record_layout_projection && name=="<anonymous union>")) ||
                prefix.size()+name.size()>96) return;
            const auto path=prefix+std::string(name);
            if (value.embedded) {
                if (depth+1<enclosing.size()) {
                    const auto begin=result.members.size();
                    const auto offset=base+child.location;
                    members(record,unit.get(value.embedded),offset,depth+1,path+".",fields);
                    // A vptr, a bit field or padding can precede the
                    // first named member. Trust only an exact start.
                    if (result.members.size()>begin && result.members[begin].offset==offset &&
                        !result.members[begin].bit_size)
                        result.members[begin].address_length=static_cast<unsigned>(path.size());
                }
                return;
            }
            for (auto i=member_start;i<result.members.size();++i)
                require(result.members[i].field.name!=path);
            if (!value.spelling.empty()) {
                if (value.floating()) ++floating_members;
                if (value.array_columns) ++matrix_members;
                result.members.push_back({record.name,base+child.location,{value.spelling,path,value.enumeration},record.bytes,
                                          value.array_count,value.union_id,
                                          prefix.empty() ? static_cast<unsigned>(path.size()) : 0u,
                                          value.array_columns});
                // Untyped local names cannot preserve a bit-pattern cast.
                if (fields && !value.union_id && !value.floating())
                    fields->push_back({path,base+child.location,value.bytes,value.array_count});
            }
        };
        if (record_layout_projection && unit.language==rust_language) {
            // Rust source member order need not equal layout order. Check
            // the recorded byte intervals in order, including overlap.
            std::vector<const Die *> ordered;
            unit.children(die,[&](const Die &child) {
                require(child.tag!=Inheritance);
                if (child.tag!=Member) return;
                require(ordered.size()<DebugTypes::RecordLayoutLimits::fields);
                ordered.push_back(&child);
            });
            std::stable_sort(ordered.begin(),ordered.end(),[](auto a,auto b){return a->location<b->location;});
            for (const auto child:ordered) visit(*child);
        } else unit.children(die,visit);
        return {end_bit,virtual_tail};
    }
    static constexpr std::array<const char *,16> regs{
        "rax","rdx","rcx","rbx","rsi","rdi","rbp","rsp","r8","r9","r10","r11","r12","r13","r14","r15"};
    void aliases(const Unit::Function &fn,bool sysv) {
        const auto slots=argument_registers(sysv);
        const auto &function=unit.at(fn.index);
        Locations reader{unit,fn};
        std::array<std::vector<Live>,6> inputs;
        U32 count=0;
        bool any=false;
        unit.children(function,[&](const Die &arg) {
            if (arg.tag!=Parameter || count>=slots.size()) return;
            const auto i=count++;
            const auto &spelling=result.parameters[i].type;
            if (!spelling.ends_with('*') || spelling.ends_with("**") || spelling=="fn*") return;
            for (const auto &r:records)
                if (spelling==r.name+"*" && unit.get(r.offset).tag==Union) return;
            auto live=reader.ranges(arg);
            if (live.empty() || live[0].begin!=fn.start || live[0].reg!=slots[i]) return;
            inputs[i]=std::move(live);
            any=true;
        });
        if (!any || fn.size>UINT32_MAX-result.entry) return;
        U32 locals=0;
        unit.children(function,[&](const Die &local) {
            if (local.tag!=Local || local.invalid || local.declaration || !local.storage_form) return;
            require(++locals<=64);
            const auto live=reader.ranges(local);
            if (live.empty()) return;
            // Neither a saved copy nor subsequent reuse of the register is
            // evidence. Intersect the two descriptions at each PC instead.
            std::vector<Live> matches;
            U32 argument=UINT32_MAX;
            for (U32 i=0;i<count;++i) {
                const auto &input=inputs[i];
                std::size_t a=0,b=0;
                while (a<input.size() && b<live.size()) {
                    const auto &x=input[a],&y=live[b];
                    const auto begin=std::max(x.begin,y.begin),end=std::min(x.end,y.end);
                    if (x.reg==y.reg && begin<end) {
                        if (argument!=UINT32_MAX && argument!=i) return;
                        argument=i;
                        matches.push_back({begin,end,x.reg});
                    }
                    if (x.end<=y.end) ++a;
                    if (y.end<=x.end) ++b;
                }
            }
            if (matches.empty()) return;
            const auto &source=origin(local);
            const auto name=unit.name(local.name.form ? local : source);
            if (!identifier(name)) return;
            for (const auto &arg:result.parameters) if (name==arg.name) return;
            auto value=type(local.type ? local.type : source.type);
            if (!value.spelling.ends_with('*') || value.spelling==result.parameters[argument].type) return;
            value.spelling.pop_back();
            if (std::none_of(records.begin(),records.end(),[&](const Record &r){return r.name==value.spelling;}))
                return;
            for (const auto &match:matches) {
                const auto begin=result.entry+static_cast<U32>(match.begin-fn.start);
                const auto end=result.entry+static_cast<U32>(match.end-fn.start);
                require(result.aliases.size()<64);
                for (const auto &old:result.aliases)
                    require(old.reg!=regs[match.reg] || old.end<=begin || old.begin>=end);
                result.aliases.push_back({std::string(name),value.spelling,argument,begin,end,regs[match.reg]});
            }
        });
    }
    // A fresh probe has either one named pointer root or one anonymous
    // stack object. Cache only the field list, never a variable or its range.
    void local_fields(Record root,std::vector<DebugTypes::Locals::Field> &fields) {
        auto &slot=layouts.locals[root.offset%layouts.locals.size()];
        if (slot.unit==unit.data.data() && slot.root==root) {
            unit.charge(slot.cost);
            fields=slot.fields;
            return;
        }
        const auto budget=unit.work;
        members(root,unit.get(root.offset),0,0,{},&fields);
        slot={unit.data.data(),std::move(root),fields,budget-unit.work};
    }
    // Only direct children have the function's scope. A parameter or an
    // unnamed variable in the same register blocks a local substitution.
    DebugTypes::Locals local_pointers(const Unit::Function &fn,const DebugTypes::Function &prototype) const {
        DebugTypes::Locals out;
        if (fn.size>UINT32_MAX-prototype.entry) return out;
        Locations reader{unit,fn};
        U32 count=0;
        unit.children(unit.at(fn.index),[&](const Die &d) {
            if ((d.tag!=Local && d.tag!=Parameter) || d.declaration || !d.storage_form) return;
            require(++count<=128);
            const auto live=reader.ranges(d);
            if (live.empty()) return;
            U32 type_id=0;
            std::string label;
            if (d.tag==Local && !d.invalid && !d.artificial) {
                const auto &source=origin(d);
                const auto name=unit.name(d.name.form ? d : source);
                if (!source.artificial && identifier(name) &&
                    std::none_of(prototype.parameters.begin(),prototype.parameters.end(),
                                 [&](const auto &p){return p.name==name;})) {
                    label=name;
                    type_id=d.type ? d.type : source.type;
                }
            }
            for (auto r:live) {
                if (r.reg==6) continue; // never replace a frame pointer
                require(out.registers.size()<512);
                const auto first=prototype.entry+static_cast<U32>(r.begin-fn.start);
                const auto last=prototype.entry+static_cast<U32>(r.end-fn.start);
                out.registers.push_back({regs[r.reg],label,first,last,type_id});
            }
        });

        // Each local gets an independent layout so a conflicting short
        // name or an unsupported record cannot affect the prototype.
        std::size_t remaining=2048;
        for (const auto &range:out.registers) {
            if (!range.type || !remaining || out.pointees.size()>=64) continue;
            auto [it,fresh]=out.pointees.try_emplace(range.type);
            if (!fresh) continue;
            auto &fields=it->second;
            try {
                Builder probe{unit,layouts,{},{}};
                const auto t=probe.type(range.type);
                if (probe.records.size()!=1 || t.spelling!=probe.records[0].name+"*") continue;
                probe.local_fields(probe.records[0],fields);
                if (fields.size()>remaining) fields.clear();
                remaining-=fields.size();
            } catch (const Unavailable &) { fields.clear(); }
        }
        if (std::none_of(out.pointees.begin(),out.pointees.end(),[](const auto &r){return !r.second.empty();}))
            return {};
        return out;
    }
    // Local storage needs an explicit frame base and single-operation
    // locations. Never bridge a gap, even when the slot is reused.
    void stack_slots(const Image &image,const Unit::Function &fn,const DebugTypes::Function &prototype,
                     DebugTypes::Locals &out,PeFrames &frames) const {
        const auto &function=unit.at(fn.index);
        const bool cfa=function.cfa_base && (image.is_elf() || (!image.symbols && !frames.data.empty()));
        if ((!function.stack_base && !cfa) || fn.size>UINT32_MAX-prototype.entry) return;
        std::size_t remaining=1024;
        Locations reader{unit,fn};
        if (function.after-fn.index>4096) return;
        bool named=false;
        auto collect=[&](const Die &d,bool direct) {
            if ((d.tag!=Local && d.tag!=Parameter) || !d.storage_form || d.declaration) return;
            std::vector<StackLocation> live;
            if (d.storage_form==FrameRelative) live.push_back({fn.start,fn.start+fn.size,d.storage});
            else reader.ranges(d,&live);
            std::erase_if(live,[&](const StackLocation &r) {
                if (!cfa) return r.displacement>=4096;
                return !r.displacement || 0u-r.displacement>8192;
            });
            if (live.empty()) return;
            const auto &source=origin(d);
            Builder probe{unit,layouts,{},{}};
            const auto value=probe.type(d.type ? d.type : source.type,1);
            require(value.bytes && value.bytes<=4096);
            std::string_view name;
            if (direct && d.tag==Local && !d.artificial && !source.artificial && !d.scoped && !source.scoped &&
                (cfa || d.storage_form==FrameRelative)) {
                const auto n=unit.name(d.name.form ? d : source);
                if (identifier(n) && std::none_of(prototype.parameters.begin(),prototype.parameters.end(),
                        [&](const auto &p){return p.name==n;})) name=n;
            }
            std::vector<DebugTypes::Locals::Field> fields;
            if (!name.empty()) {
                named=true;
                if (value.embedded) {
                    const Record record{{},value.embedded,value.bytes,false};
                    try { probe.local_fields(record,fields); }
                    catch (const Unavailable &) { fields.clear(); }
                } else if (!value.union_id && !value.floating()) {
                    fields.push_back({{},0,value.bytes,value.array_count});
                }
            }
            for (auto r:live) {
                const auto displacement=cfa ? 0u-r.displacement : r.displacement;
                require(out.slots.size()<128 && fields.size()<=remaining);
                remaining-=fields.size();
                const auto begin=prototype.entry+static_cast<U32>(r.begin-fn.start);
                const auto end=prototype.entry+static_cast<U32>(r.end-fn.start);
                out.slots.push_back({std::string(name),begin,end,displacement,value.bytes,fields});
            }
        };
        unit.children(function,[&](const Die &d){collect(d,true);});
        if (!named) {
            out.slots.clear();
            return;
        }
        // Inlined or nested scopes may reuse the same storage. Only keep
        // their locations as blockers. Without a list, assume the whole
        // function is live rather than guessing a lexical block's extent.
        for (auto i=fn.index+1;i<function.after;i=unit.source.nodes[i].after)
            for (auto j=i+1;j<unit.source.nodes[i].after;++j) collect(unit.at(j),false);
        if (cfa && !out.slots.empty()) {
            const auto end=prototype.entry+static_cast<U32>(fn.size);
            const auto extent=image.function_range(prototype.entry);
            require(extent && extent->first==prototype.entry && extent->second==end);
            const auto rules=image.is_elf() ? elf_frame(image,prototype.entry,end) :
                frames.instructions(fn.start,fn.size);
            fixed_cfa(out,rules,prototype.entry,end,!image.symbols);
        }
    }
    // Source order and the two physical register sequences differ on
    // SysV. Accept only complete, non-variadic lists with each actual
    // parameter described in its expected register or stack slot at entry.
    void verify_inputs(const Unit::Function &fn,unsigned xmm,bool sysv) {
        const auto slots=argument_registers(sysv);
        // A hidden result needs at least one explicit integer/address
        // argument in RSI or RDX, in addition to a checked record layout.
        if (sysv) require(xmm<=8 && result.parameters.size()>xmm &&
                          (!result.hidden_result || result.parameters.size()-xmm<slots.size()));
        Locations locations{unit,fn};
        unsigned i=0,integer=result.hidden_result,vector=0;
        bool gpr=false;
        unit.children(unit.at(fn.index),[&](const Die &d) {
            if (d.tag!=Parameter) return;
            require(i<result.parameters.size() && !d.declaration);
            // Win64 has one slot sequence even when successive arguments
            // alternate between GPR and XMM. SysV numbers them separately.
            const auto &type=result.parameters[i].type;
            const bool fp=type=="f32" || type=="f64";
            const auto slot=sysv ? (fp ? vector++ : integer++) : i+result.hidden_result;
            ++i;
            if ((!sysv || !fp) && slot>=slots.size()) {
                // The seventh SysV integer is at CFA+0, independently
                // of the (unspilled) XMM sequence. Win64 has four home
                // slots and places the fifth argument at CFA+32.
                require(unit.at(fn.index).cfa_base);
                if (sysv) sysv_stack=true;
                const auto offset=(sysv ? slot-6 : slot)*8u;
                if (d.storage_form==FrameRelative) require(d.storage==offset);
                else {
                    std::vector<StackLocation> live;
                    locations.ranges(d,&live);
                    require(!live.empty() && live.front().begin==fn.start && live.front().displacement==offset);
                }
                return;
            }
            const auto expected=fp ? 17+slot : slots[slot];
            const auto live=locations.ranges(d,nullptr,true);
            require(!live.empty() && live.front().begin==fn.start && live.front().reg==expected);
            gpr|=!fp;
        });
        require(gpr && i==result.parameters.size());
    }
    void expand(std::size_t first) {
        for (auto i=first;i<records.size() && !members_full();++i) {
            const auto record=records[i]; // traversal can append to records
            members(record,unit.get(record.offset),0,0,{});
        }
        // Keep the original total bound in the cache and after aliases.
        // During traversal at most 128 extra matrices are pending. Only
        // discard the latest of those, once recursive indices are dead.
        constexpr auto limit=ordinary_limit+extra_limit;
        if (result.members.size()>limit) {
            const auto excess=result.members.size()-limit;
            require(excess<=matrix_members);
            matrix_members-=static_cast<U32>(excess);
            auto &items=result.members;
            auto cut=items.end();
            for (auto left=excess;left;) {
                require(cut!=items.begin());
                --cut;
                if (cut->array_columns) --left;
            }
            items.erase(std::remove_if(cut,items.end(),[](const auto &m) {
                return m.array_columns!=0;
            }),items.end());
        }
    }
    void prototype_fields() {
        if (records.empty()) return;
        // Member types use level >= 1, independent of ABI and argument
        // locations. Match every root in order, including typedef names.
        U32 key=0;
        for (const auto &r:records) key=key*31+r.offset;
        auto &slot=layouts.prototypes[key%layouts.prototypes.size()];
        if (slot.unit==unit.data.data() && slot.roots==records.size() &&
            std::equal(records.begin(),records.end(),slot.records.begin())) {
            // Charge the same traversal budget before checking aliases.
            unit.charge(slot.cost);
            examined+=slot.examined;
            require(examined<=4096);
            records=slot.records;
            result.members=slot.members;
            result.vtables=slot.vtables;
            floating_members=slot.floating;
            matrix_members=slot.matrices;
            return;
        }
        const auto roots=records.size();
        const auto before=examined;
        const auto budget=unit.work;
        expand(0);
        slot={unit.data.data(),roots,examined-before,floating_members,matrix_members,records,result.members,
              result.vtables,budget-unit.work};
    }
    DebugTypes::Function build(const Unit::Function &fn,U32 entry,bool sysv) {
        const auto &function=unit.at(fn.index);
        result.entry=entry;
        result.result=variable(function);
        const auto &source=origin(function);
        result.linkage=linkage(function,result.result.name);
        const bool method=function.object || source.object;
        U32 abstract_object=0;
        if (method && !function.object) {
            // GCC may put DW_AT_object_pointer on the abstract instance
            // and declaration only. Require both and a concrete reference
            // to the exact artificial parameter before consuming a slot.
            const auto &abstract=unit.get(function.origin);
            require(function.abstract_ref && !abstract.abstract_ref && !abstract.declaration &&
                    abstract.origin==source.offset && abstract.object && source.declaration);
            abstract_object=abstract.object;
        }
        std::array<U32,16> origins{};
        unsigned unnamed=0,xmm=0;
        bool stack_reference=false;
        auto arguments=[&](const Die &owner) {
            unit.children(owner,[&](const Die &child) {
                require(child.tag!=Variadic);
                if (child.tag!=Parameter) return;
                require(result.parameters.size()<origins.size());
                origins[result.parameters.size()]=child.origin;
                auto arg=variable(child,&owner==&function);
                const auto index=result.parameters.size()-(sysv ? xmm : 0)+result.hidden_result;
                if (arg.type=="f32" || arg.type=="f64") {
                    require(!arg.name.empty());
                    ++xmm;
                }
                // A hidden ABI slot is usable only as the explicitly named
                // C++ object pointer. Require the concrete parameter DIE and
                // its entry register, even if there is a class declaration.
                const bool object=method && result.parameters.empty();
                require((child.artificial || origin(child).artificial)==object);
                if (object) {
                    require(arg.name=="this");
                    if (abstract_object)
                        require(child.abstract_ref && child.origin==abstract_object &&
                                unit.name(origin(child))=="this");
                    else require(child.offset==function.object);
                    const auto known=std::find_if(records.begin(),records.end(),[&](const auto &r){
                        return r.bytes && arg.type==r.name+"*";
                    });
                    require(known!=records.end());
                    if (result.result.name==known->name || result.result.name.starts_with('~'))
                        bind_lifetime(function,*known);
                }
                if (((win64_inputs && index>=4) || (register_inputs && index>=6)) &&
                    arg.type.ends_with('&') && !arg.name.empty()) {
                    stack_reference=true; // verify the full sequence below
                } else if (object || arg.type.ends_with('&') || arg.name.empty()) {
                    const auto slots=argument_registers(sysv);
                    const auto live=Locations{unit,fn}.ranges(child);
                    require(index<slots.size() && !live.empty() && live[0].begin==fn.start && live[0].reg==slots[index]);
                    if (arg.name.empty()) {
                        // This is an ABI slot, not a recovered source name.
                        require(!child.declaration && !arg.type.ends_with('&'));
                        arg.name="arg"+std::to_string(index+1);
                        unnamed|=1u<<result.parameters.size();
                    }
                } else if (register_inputs && !method && !result.hidden_result && !xmm &&
                           &owner==&function && !function.scoped && !child.declaration &&
                           !child.scoped && child.storage_form==Exprloc) {
                    // A named integer can occupy a different GPR even when
                    // DW_AT_calling_convention is absent. Only a single
                    // DW_OP_regN covers entry; fragments are not evidence.
                    const auto slots=argument_registers(sysv);
                    if (index<slots.size() && child.storage!=0x50+slots[index] &&
                        !Locations{unit,fn}.ranges(child).empty()) input_conflict=true;
                }
                for (const auto &previous:result.parameters) require(arg.name!=previous.name);
                result.parameters.push_back(std::move(arg));
            });
        };
        arguments(function);
        require(!method || !result.parameters.empty());
        require(!result.result.name.starts_with('~') || result.destructor);
        if (result.constructor || result.destructor) {
            const auto suffix=std::string_view(*result.linkage).substr(lifetime+2);
            require(!unnamed && (result.parameters.size()==1)==(suffix=="v"));
            require(!result.destructor || result.parameters.size()==1);
        }
        if (&source!=&function) {
            if (result.parameters.empty()) arguments(source);
            else {
                const auto &direct=unit.get(function.origin);
                bool phase=false;
                auto validate=[&](const Die &owner) {
                    U32 count=0;
                    bool seen_phase=false;
                    unit.children(owner,[&](const Die &d) {
                        require(d.tag!=Variadic);
                        if (d.tag!=Parameter) return;
                        if (result.destructor && generic_lifetime && &direct!=&source && count==1) {
                            // GCC's abstract destructor can additionally
                            // describe the phase. It is absent from D1/D2.
                            require(!seen_phase && !d.invalid && d.artificial && type(d.type,0,true).spelling=="i32");
                            if (&owner==&direct) {
                                require(unit.name(d)=="__in_chrg");
                                phase=true;
                            } else require(phase && (!d.name.form || unit.name(d)=="__in_chrg"));
                            seen_phase=true;
                            return;
                        }
                        require(count<result.parameters.size() && !d.invalid && d.artificial==(method && !count));
                        if (&owner==&direct) require(!origins[count] || origins[count]==d.offset);
                        else require(origins[count]);
                        if (method && !count) require(!owner.object || owner.object==d.offset);
                        require(type(d.type,0,true).spelling==result.parameters[count].type);
                        ++count;
                    });
                    require(count==result.parameters.size());
                    require(!phase || seen_phase);
                };
                validate(direct);
                if (&direct!=&source) validate(source);
            }
        }
        const auto op=DebugTypes::member_operator(result.result.name);
        const bool postfix=result.hidden_result &&
            (result.result.name=="operator++" || result.result.name=="operator--");
        if (op.inputs) {
            require(method && result.parameters.size()==op.inputs+postfix);
            if (postfix) {
                require(result.parameters[0].type==result.result.type+"*" && result.parameters[1].type=="i32");
            } else if (op.self_reference) {
                // Both uses were resolved against the same unique record
                // DIE. Only the returned address is carried in RAX.
                const auto &owner=result.parameters.front().type;
                require(owner.ends_with('*') && result.result.type==owner.substr(0,owner.size()-1)+"&");
            } else require(result.result.type=="bool");
        }
        if (result.template_receiver) {
            require(method && !op.inputs && !result.hidden_result && result.result_member.empty() &&
                    !records.empty() && result.parameters.front().type==records.front().name+"*" &&
                    result.result.name!=std::string_view(records.front().name).substr(0,records.front().name.find('<')));
        }
        const bool fp_result=result.result.type=="f32" || result.result.type=="f64";
        if (!result.packed_result.empty()) {
            require(win64_inputs && !sysv && !xmm && !unnamed && result.parameters.size()<=1);
            if (!result.parameters.empty()) {
                require(result.parameters.front().type.ends_with('*'));
                verify_inputs(fn,0,false);
            }
        } else if (xmm || fp_result || stack_reference || result.constructor || result.destructor ||
                   !result.result_member.empty() || op.inputs ||
                   result.hidden_result || result.template_receiver) {
            // MinGW places the result buffer before this, unlike MSVC
            // instance methods. Every source parameter must corroborate
            // the shift. Keep PE mixed inputs separate from hidden results.
            require(!unnamed || (postfix && unnamed==2));
            require(sysv ? register_inputs : (win64_inputs && (!result.hidden_result || !xmm)));
            verify_inputs(fn,xmm,sysv);
            checked_win64=!sysv;
        }
        if (!result.result_member.empty() || !result.packed_result.empty()) {
            require(!xmm);
            const auto id=unalias(function.type ? function.type : source.type).offset;
            for (const auto &record:records)
                require(record.name!=result.result.type || record.offset==id);
        }
        if (unnamed || result.hidden_result) {
            // Include nested lexical scopes and the corresponding abstract
            // instance. An unresolved name cannot disprove a collision.
            const auto check_names=[&](const Die &owner) {
                for (auto i=owner.index+1;i<owner.after;++i) {
                    require(++examined<=4096);
                    const auto &local=unit.at(i);
                    if (local.tag!=Local && local.tag!=Parameter) continue;
                    const auto &decl=origin(local);
                    if (!local.name.form && !decl.name.form) continue;
                    const auto name=unit.name(local.name.form ? local : decl);
                    require(name.data());
                    if (result.hidden_result) require(name!="sret");
                    for (unsigned j=0;j<result.parameters.size();++j)
                        if (unnamed&(1u<<j)) require(name!=result.parameters[j].name);
                }
            };
            check_names(function);
            if (function.origin) {
                const auto &direct=unit.get(function.origin);
                check_names(direct);
                if (&direct!=&source) check_names(source);
            }
        }
        // Limit traversal to the prototype and one nested record pointer.
        // Self-references reuse an existing record without walking it again.
        prototype_fields();
        if (result.hidden_result) {
            // The size of a record alone does not rule out a register
            // vector. Require ordinary fields in the first eightbyte
            // and beyond the ABI's direct result size.
            bool first=false,later=false;
            for (const auto &m:result.members) {
                if (m.record!=result.result.type || m.union_id || m.array_count || m.bit_size) continue;
                first|=!m.offset;
                later|=m.offset>=(sysv ? 16u : 8u);
            }
            require(first && later);
        }
        const auto original=result.members.size(),original_tables=result.vtables.size();
        if (!xmm && !result.hidden_result && !members_full() && !result.parameters.empty()) {
            try {
                const auto first=records.size();
                aliases(fn,sysv);
                expand(first);
                std::erase_if(result.aliases,[&](const auto &a) {
                    return std::none_of(result.members.begin(),result.members.end(),
                                        [&](const auto &m){return m.record==a.record;});
                });
            } catch (const Unavailable &) {
                result.members.resize(original);
                result.vtables.resize(original_tables);
                result.aliases.clear();
            }
        }
        return std::move(result);
    }
};

// Names are evidence about possible storage layouts only. Do not call the
// function type resolver here: that would register a variant's pointee as
// if it were a known field in the enclosing record.
struct UnionNames {
    const Unit &unit;
    U32 width;
    DebugTypes::Choices choices{};
    unsigned budget=64;

    const Die &type(U32 id) const {
        for (unsigned n=0;n<12;++n) {
            const auto &die=unit.get(id);
            require(!die.invalid && !die.declaration && !die.bit_size && die.bit_offset==UINT32_MAX);
            if (die.tag!=Typedef && die.tag!=Const && die.tag!=Volatile && die.tag!=Restrict) return die;
            id=die.type;
        }
        throw Unavailable{};
    }
    void collect(const Die &record,U32 within,const std::string &prefix={},unsigned depth=0) {
        require(record.size && within<record.size && width<=record.size-within && depth<4);
        U32 end=0;
        unit.children(record,[&](const Die &m) {
            require(budget-- && m.tag!=Inheritance);
            if (m.tag!=Member || m.declaration) return;
            require(!m.invalid && !m.artificial);
            if (m.bit_size || m.bit_offset!=UINT32_MAX) return;
            const auto at=record.tag==Union ? 0 : m.location;
            if (record.tag==Union) require(!m.location || m.location==UINT32_MAX);
            else require(at>=end);
            require(at<record.size);
            const auto &t=type(m.type);
            const auto bytes=t.tag==Pointer ? 8u : t.size;
            require(bytes<=record.size-at && (!m.size || m.size==bytes));
            if (t.tag==Pointer) require(!t.size || t.size==8);
            end=at+std::max(1u,bytes);
            if (at>within || within+width>at+bytes) return;
            const auto name=unit.name(m);
            require(identifier(name) && prefix.size()+name.size()<=32);
            auto path=prefix+std::string(name);
            if (t.tag==Structure || t.tag==Class)
                collect(t,within-at,path+".",depth+1);
            // A nested union contributes its own name at full width. Never
            // recursively enumerate its alternatives or follow a pointer.
            else if (within==at && bytes==width &&
                     (t.tag==Base || t.tag==Enumeration || t.tag==Pointer || t.tag==Union))
                require(choices.add(path));
        });
    }
};

struct AddressRange { U64 begin,end,unit; };

const AddressRange *covering(std::span<const AddressRange> ranges,U64 va) {
    const auto it=std::upper_bound(ranges.begin(),ranges.end(),va,[](U64 pc,const auto &r){return pc<r.begin;});
    return it!=ranges.begin() && va<it[-1].end ? &it[-1] : nullptr;
}

// Large Clang builds frequently omit .debug_aranges. Read just the initial
// compile-unit DIE, skip the body by its declared length, and use its exact
// low/high PC or range list. No partial index is published on failure.
void index_roots(const Sections &sections,std::vector<AddressRange> &result,std::span<const AddressRange> indexed,
                 std::span<const U64> known,std::span<const U64> empty) {
    std::size_t seen_known=0,seen_empty=0;
    U32 root_bytes=1u<<20,abbrev_bytes=1u<<20,range_ops=max_ranges,units=0;
    std::vector<bool> verified(indexed.size());
    Lists lists;
    lists.headers=4096;
    for (U64 offset=0;offset<sections.info.size();) {
        require(++units<=4096);
        const Header header(sections,offset,UINT32_MAX);
        const bool no_ranges=std::binary_search(empty.begin(),empty.end(),offset);
        const bool indexed_unit=std::binary_search(known.begin(),known.end(),offset);
        require(!no_ranges || !indexed_unit);
        seen_empty+=no_ranges;
        seen_known+=indexed_unit;
        const auto data=header.entries().first(std::min<U64>({header.entries().size(),root_bytes,8192}));
        Cursor entries{data};
        const auto wanted=entries.leb();
        require(wanted && wanted<=4096 && header.table<sections.abbrev.size());
        const auto table=sections.abbrev.subspan(header.table,
                            std::min<U64>(abbrev_bytes,sections.abbrev.size()-header.table));
        Cursor codes{table};
        Code root;
        for (;;) {
            const auto id=codes.leb();
            require(id && id<=4096);
            root=read_code(codes);
            if (id==wanted) break;
        }
        require(root.tag==CompileUnit);
        abbrev_bytes-=static_cast<U32>(table.size()-codes.data.size());
        Value low{},high{},ranges{};
        U64 anchor=absent;
        Bytes addresses;
        for (const auto &attr:root.attributes) {
            const auto value=read_value(entries,attr,data);
            switch (attr.kind) {
            case LowPC: low=value; break;
            case HighPC: high=value; break;
            case Ranges: ranges=value; break;
            case AddressBase:
                require(!header.legacy && value.form==SecOffset);
                addresses=contribution(sections.addresses,value.value,8);
                break;
            case RangesBase:
                require(!header.legacy && value.form==SecOffset);
                anchor=value.value;
                break;
            default: break;
            }
        }
        root_bytes-=static_cast<U32>(data.size()-entries.data.size());
        auto add=[&](U64 begin,U64 end) {
            require(begin<=end && end!=absent);
            if (begin==end) return;
            if (indexed_unit) {
                auto it=std::upper_bound(indexed.begin(),indexed.end(),begin,
                                         [](U64 pc,const auto &range){return pc<range.end;});
                // Check that the explicit row is compatible with this
                // compilation unit, even when its root covers a wider area.
                for (;it!=indexed.end() && it->begin<end;++it) {
                    require(range_ops);
                    --range_ops;
                    if (it->unit==offset && it->begin>=begin && it->end<=end)
                        verified[static_cast<std::size_t>(it-indexed.begin())]=true;
                }
            }
            const auto *range=covering(indexed,begin);
            if (range && range->unit==offset && range->end>=end) return;
            require(result.size()<max_ranges-indexed.size());
            result.push_back({begin,end,offset});
        };
        const auto pc=address_of(addresses,low);
        if (ranges.form) {
            require(!high.form && (ranges.form==SecOffset || ranges.form==Rnglistx));
            const auto section=header.legacy ? sections.legacy_ranges : sections.ranges;
            const auto body=lists.at(section,anchor,ranges,header.legacy);
            ListCursor list{{body},addresses,pc,header.legacy};
            U64 begin,end;
            while (list.next(begin,end,range_ops,false)) add(begin,end);
        } else if (low.form || high.form || (root.children && !no_ranges)) {
            require(pc!=absent && high.form);
            add(pc,high.constant() ? ListCursor::plus(pc,high.value) : address_of(addresses,high));
        }
        offset+=header.bytes.size();
    }
    require(seen_known==known.size() && seen_empty==empty.size() &&
            std::ranges::all_of(verified,[](bool covered){return covered;}));
}

bool read_aranges(const Sections &sections,std::vector<AddressRange> &result,std::vector<U64> &empty) {
    auto data=sections.aranges;
    if (data.size()>max_info) return false;
    bool coherent=true;
    while (!data.empty()) {
        const auto length=field<U32>(data,0);
        if (!length) {
            require(std::all_of(data.begin(),data.end(),[](auto b){ return b==0; }));
            break;
        }
        require(length>=28 && length<=data.size()-4 && (length+4)%16==0);
        const auto rows=data.first(length+4);
        require(field<U16>(rows,4)==2 && rows[10]==8 && !rows[11]);
        const auto unit=field<U32>(rows,6);
        require(unit<sections.info.size());
        bool terminated=false;
        for (U32 pos=16;pos<rows.size();pos+=16) {
            const auto va=field<U64>(rows,pos),size=field<U64>(rows,pos+8);
            if (!va && !size) { terminated=pos+16==rows.size(); break; }
            if (!size || va>UINT64_MAX-size) {
                coherent=false;
                continue;
            }
            require(result.size()<max_ranges);
            result.push_back({va,va+size,unit});
        }
        require(terminated);
        // An empty set explicitly covers no addresses for this unit.
        // Keep it distinct from a compilation unit omitted by the index.
        if (length==28) {
            if (empty.size()<4096) empty.push_back(unit);
            else coherent=false;
        }
        data=data.subspan(rows.size());
    }
    return coherent;
}

void normalize(std::vector<AddressRange> &result) {
    std::sort(result.begin(),result.end(),[](auto a,auto b){return a.begin<b.begin;});
    std::size_t used=0;
    for (const auto range:result) {
        if (used && range.begin<result[used-1].end) {
            require(range.unit==result[used-1].unit);
            result[used-1].end=std::max(result[used-1].end,range.end);
        } else result[used++]=range;
    }
    result.resize(used);
}

// With only this in RCX, an after-this result buffer could still occupy
// RDX. Follow each path until return or the first full definition of RDX.
// A read before that point, a call, or an unknown edge leaves it ambiguous.
void exclude_second_input(Bytes code) {
    std::array<std::uint8_t,128> marks{},pending{};
    require(code.size()<=marks.size());
    std::size_t count=0;
    auto schedule=[&](U64 offset) {
        require(offset<code.size() && marks[offset]!=2);
        if (marks[offset]) return;
        marks[offset]=1;
        pending[count++]=static_cast<std::uint8_t>(offset);
    };
    auto second=[](ZydisRegister reg) {
        return ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,reg)==ZYDIS_REGISTER_RDX;
    };
    schedule(0);
    while (count) {
        const auto at=pending[--count];
        if (code[at]==0xc3) continue;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand op[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        require(intel_decoder().read(code.subspan(at),ins,op) && visible_data(ins) &&
                ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY);
        const auto next=unsigned(at)+ins.length;
        for (auto i=unsigned(at)+1;i<next;++i) {
            require(!marks[i]);
            marks[i]=2;
        }
        if (ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR || ins.meta.category==ZYDIS_CATEGORY_COND_BR) {
            require(ins.operand_count_visible==1 && op[0].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && op[0].imm.is_relative);
            schedule(next+op[0].imm.value.s);
            if (ins.meta.category==ZYDIS_CATEGORY_COND_BR) schedule(next);
            continue;
        }
        require(ins.meta.category==ZYDIS_CATEGORY_DATAXFER || ins.meta.category==ZYDIS_CATEGORY_BINARY ||
                ins.meta.category==ZYDIS_CATEGORY_LOGICAL || ins.meta.category==ZYDIS_CATEGORY_CMOV ||
                ins.mnemonic==ZYDIS_MNEMONIC_LEA || ins.mnemonic==ZYDIS_MNEMONIC_NOP);
        if ((ins.mnemonic==ZYDIS_MNEMONIC_XOR || ins.mnemonic==ZYDIS_MNEMONIC_SUB) &&
            op[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            op[0].reg.value==op[1].reg.value && second(op[0].reg.value) && op[0].size>=32) continue;
        bool killed=false;
        for (unsigned i=0;i<ins.operand_count_visible;++i) {
            const auto &v=op[i];
            if (v.type==ZYDIS_OPERAND_TYPE_MEMORY)
                require(!second(v.mem.base) && !second(v.mem.index));
            if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !second(v.reg.value)) continue;
            require(!(v.actions&ZYDIS_OPERAND_ACTION_MASK_READ));
            killed|=v.actions==ZYDIS_OPERAND_ACTION_WRITE && v.size>=32;
        }
        if (!killed) schedule(next);
    }
}

// Evidence for a register return is local to the exact DWARF body. No
// stores, calls, implicit inputs or alternate exits. In particular, never
// accept a hidden destination pointer copied from RCX into RAX.
bool packed_leaf(Bytes code,bool pointer,bool floating) {
    if (code.size()>128) return false;
    std::array<bool,ZYDIS_REGISTER_MAX_VALUE+1> defined{};
    defined[ZYDIS_REGISTER_RIP]=true;
    defined[ZYDIS_REGISTER_RCX]=pointer;
    bool returned=false;
    while (!code.empty()) {
        if (code.size()==1) return code.front()==0xc3 && returned;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand op[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!intel_decoder().read(code,ins,op)) return false;
        code=code.subspan(ins.length);
        if (ins.operand_count_visible!=2 || op[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
        const auto dest=op[0].reg.value;
        const auto &src=op[1];
        const bool read=src.type==ZYDIS_OPERAND_TYPE_MEMORY && src.size==64 && ins.address_width==64 &&
                        src.mem.segment==ZYDIS_REGISTER_DS && src.mem.index==ZYDIS_REGISTER_NONE &&
                        defined[src.mem.base];
        const bool xmm=src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                       src.reg.value>=ZYDIS_REGISTER_XMM0 && src.reg.value<=ZYDIS_REGISTER_XMM15 &&
                       defined[src.reg.value];
        switch (ins.mnemonic) {
        case ZYDIS_MNEMONIC_MOV:
            if (op[0].size!=64 || !read) return false;
            break;
        case ZYDIS_MNEMONIC_MOVQ:
            if (!read && !xmm) return false;
            break;
        case ZYDIS_MNEMONIC_ADDPS: case ZYDIS_MNEMONIC_SUBPS: case ZYDIS_MNEMONIC_MULPS:
            if (!floating || !defined[dest] || !xmm) return false;
            break;
        default: return false;
        }
        defined[dest]=true;
        returned=dest==ZYDIS_REGISTER_RAX;
    }
    return false;
}
} // namespace

struct DebugTypes::State {
    Builder::Layouts layouts;
    Sections sections;
    std::optional<std::vector<AddressRange>> ranges;
    std::vector<AddressRange> root_ranges;
    std::vector<U64> empty_ranges;
    bool roots_checked=false,range_rows_valid=false,coverage_complete=false,index_unreadable=false;

    // Caller, callee and forwarded field lookups often alternate between
    // translation units. Charge retained allocations, not on-disk lengths.
    // The no-index fallback is one atomic entry even if it has many CUs.
    static constexpr std::size_t byte_limit=64u<<20,group_limit=128;
    struct Group {
        U64 offset;
        std::vector<UnitIndex> units;
        std::size_t bytes;
    };
    std::list<Group> recent;
    std::map<U64,std::list<Group>::iterator> cached;
    std::size_t retained=0;

    std::vector<UnitIndex> parse(U64 target) const {
        Budget budget;
        std::vector<UnitIndex> result;
        if (target!=absent) {
            result.emplace_back(sections,target,budget);
            return result;
        }
        // Clang often omits .debug_aranges. Bound the *whole* fallback scan
        // and publish it only if all CUs fit, so a duplicate cannot be hidden.
        require(sections.info.size()<=max_info);
        for (U32 offset=0;offset<sections.info.size();) {
            require(result.size()<512);
            auto &unit=result.emplace_back(sections,offset,budget);
            offset+=static_cast<U32>(unit.data.size());
        }
        return result;
    }

    const std::vector<UnitIndex> &load(U64 target) {
        if (!recent.empty() && recent.front().offset==target) return recent.front().units;
        const auto pos=cached.lower_bound(target);
        if (pos!=cached.end() && pos->first==target) {
            recent.splice(recent.begin(),recent,pos->second);
            return recent.front().units;
        }
        std::vector<UnitIndex> units;
        try {
            units=parse(target);
        } catch (const Unavailable &) {
            // A failed optional lookup is specific to this exact CU.
            // Remember it without retaining a partially decoded tree.
        }
        auto bytes=sizeof(Group)+units.capacity()*sizeof(UnitIndex);
        for (const auto &u:units) bytes+=u.retained_bytes();
        recent.push_front({target,std::move(units),bytes});
        cached.emplace_hint(pos,target,recent.begin());
        retained+=bytes;
        while (recent.size()>1 && (retained>byte_limit || recent.size()>group_limit)) {
            retained-=recent.back().bytes;
            cached.erase(recent.back().offset);
            recent.pop_back();
        }
        return recent.front().units;
    }

    std::optional<U64> select(U64 va) {
        if (!ranges) {
            std::vector<AddressRange> initial;
            range_rows_valid=read_aranges(sections,initial,empty_ranges);
            normalize(initial);
            ranges=std::move(initial);
        }
        const auto *match=covering(*ranges,va);
        if (!match && !roots_checked && (!ranges->empty() || !empty_ranges.empty() || sections.info.size()>max_info)) {
            // A CU may have no .debug_aranges record or an incomplete one.
            // Its root ranges can locate a missing entry. Keep explicit
            // ranges authoritative and publish the fallback only if verified.
            roots_checked=true;
            std::vector<U64> known;
            known.reserve(ranges->size());
            for (auto range:*ranges) known.push_back(range.unit);
            std::sort(known.begin(),known.end());
            known.erase(std::unique(known.begin(),known.end()),known.end());
            auto empty=std::move(empty_ranges);
            std::sort(empty.begin(),empty.end());
            empty.erase(std::unique(empty.begin(),empty.end()),empty.end());
            std::vector<AddressRange> fallback;
            index_roots(sections,fallback,*ranges,known,empty);
            normalize(fallback);
            root_ranges=std::move(fallback);
            coverage_complete=range_rows_valid;
        }
        if (!match && roots_checked) {
            require(coverage_complete);
            match=covering(root_ranges,va);
            if (!match) return {};
        }
        U64 target=absent;
        U64 limit=absent;
        if (match) {
            target=match->unit;
            limit=match->end;
        } else require(range_rows_valid);
        load(target);
        return limit;
    }

    struct Body {
        const UnitIndex *unit=nullptr;
        const Unit::Function *function=nullptr;
        std::optional<std::pair<U32,U32>> range;
    };
    Body body(const Image &image,U32 entry,std::size_t code_bytes,EntryEvidence *evidence=nullptr) {
        Body found;
        if (!code_bytes || image.pe.image_base>UINT64_MAX-entry) return found;
        const auto va=image.pe.image_base+entry;
        const auto covered=select(va);
        if (!covered) {
            if (evidence) *evidence=EntryEvidence::Absent;
            return found;
        }
        auto limit=*covered;
        if (recent.front().units.empty()) return found;
        for (const auto &unit:recent.front().units) {
            const auto &functions=unit.functions;
            auto it=std::lower_bound(functions.begin(),functions.end(),va,
                                     [](const auto &fn,U64 key){return fn.start<key;});
            require(it==functions.begin() || it[-1].furthest<=va);
            if (it!=functions.end() && it->start==va) {
                if (evidence) *evidence=EntryEvidence::Declared;
                require(!found.unit && it->size && it->size<=code_bytes);
                found.unit=&unit;
                found.function=&*it++;
            }
            if (it!=functions.end()) limit=std::min(limit,it->start);
        }
        if (!found.unit) {
            if (evidence) *evidence=EntryEvidence::Absent;
            return found;
        }
        if (found.function->size>limit-va) return {};
        found.range=image.function_range(entry);
        if (found.range)
            require(found.range->first==entry && found.function->size<=found.range->second-entry);
        return found;
    }
};

void DebugTypes::names(const Image &image,debug::Names &out) {
    try {
        Sections sections;
        if (image.is_elf()) sections.elf(image.bytes);
        else if (!image.symbols && image.pe.pe64 && image.pe.machine==0x8664) sections.pe(image);
        if (sections.info.empty() || sections.abbrev.empty()) return;
        Budget budget;
        for (std::size_t offset=0;offset<sections.info.size();) {
            const UnitIndex unit(sections,offset,budget,&image,&out);
            require(!unit.data.empty());
            offset+=unit.data.size();
        }
    } catch (const Unavailable &) {out.partial=true;}
}

DebugTypes::DebugTypes(const Image &image) {
    if (!image.pe.valid) return;
    Sections sections;
    try {
        if (image.is_elf()) sections.elf(image.bytes);
        else if (!image.symbols && image.pe.pe64 && image.pe.machine==0x8664) sections.pe(image);
    } catch (const Unavailable &) { return; }
    if (!sections.info.empty() && !sections.abbrev.empty()) {
        state=std::make_unique<State>();
        state->sections=sections;
    }
}
DebugTypes::~DebugTypes()=default;

std::vector<DebugTypes::RecordLayout> DebugTypes::record_layouts(const Image &image,U32 entry,RecordFilter filter) {
    std::vector<RecordLayout> result;
    if (!state || state->index_unreadable || !filter) return result;
    try {
        const auto selected=state->body(image,entry,image.at(entry,true).size());
        if (!selected.unit || selected.function->split) return result;
        Unit view(*selected.unit);
        RecordLanguage language;
        switch (view.language) {
        case 0x04: case 0x19: case 0x1a: case 0x21: case 0x2a: case 0x2b:
            language=RecordLanguage::Cpp;
            break;
        case rust_language:
            language=RecordLanguage::Rust;
            break;
        default: return result;
        }
        Builder declaration{view,state->layouts,{},{}};
        const auto &function=view.at(selected.function->index);
        const auto &source=declaration.origin(function);
        const auto project=[&](U32 ref,std::string_view variable,RecordBinding binding) {
            if (!ref || result.size()>=RecordLayoutLimits::objects) return;
            try {
                auto reference=RecordReference::Value;
                const Die *record=nullptr;
                for (unsigned depth=0;depth<24;++depth) {
                    const auto &type=view.get(ref);
                    require(!type.invalid && !type.declaration && !type.bit_size && type.bit_offset==UINT32_MAX);
                    if (type.tag==Class || type.tag==Structure) {
                        record=&type;
                        break;
                    }
                    if (type.tag==Pointer || type.tag==Reference) {
                        require(reference==RecordReference::Value && (!type.size || type.size==8));
                        reference=type.tag==Pointer ? RecordReference::Pointer : RecordReference::Reference;
                    } else require(type.tag==Typedef || type.tag==Const || type.tag==Volatile || type.tag==Restrict);
                    if (!type.type) return;
                    ref=type.type;
                }
                if (!record || !record->size) return;
                const auto name=view.spelling(record->name,RecordLayoutLimits::name_bytes);
                if (name.empty() || !filter(language,name) ||
                    !std::ranges::all_of(name,[](unsigned char c){return c>=32 && c<127;})) return;

                // Follow the existing subtree boundaries. Decode only the
                // enclosing namespaces and charge skipped siblings as work.
                std::string qualified;
                for (U32 i=1;i<record->index;) {
                    view.charge(sizeof(UnitIndex::Node));
                    const auto after=selected.unit->nodes[i].after;
                    if (after<=record->index) {
                        i=after;
                        continue;
                    }
                    const auto &scope=view.at(i++);
                    const auto part=view.name(scope);
                    require(scope.tag==Namespace && !scope.invalid && identifier(part) &&
                            qualified.size()+part.size()+2+name.size()<RecordLayoutLimits::name_bytes);
                    qualified+=part;
                    qualified+="::";
                }
                qualified+=name;
                Builder fields{view,state->layouts,{},{}};
                fields.record_layout_projection=true;
                const Builder::Record root{qualified,record->offset,record->size,false};
                if (fields.members(root,*record,0,0,{}).virtual_tail || fields.result.members.empty() ||
                    fields.result.members.size()>RecordLayoutLimits::fields) return;
                result.push_back({std::move(qualified),std::string(variable),record->size,language,binding,reference,
                                  RecordSource::Dwarf,std::move(fields.result.members)});
            } catch (const Unavailable &) {} // an unsupported layout is not evidence about another declaration
        };
        project(function.type ? function.type : source.type,"",RecordBinding::Result);
        unsigned declarations=0;
        unsigned parameters=0;
        view.children(function,[&](const Die &local) {
            if (++declarations>RecordLayoutLimits::declarations || result.size()>=RecordLayoutLimits::objects)
                throw Unavailable{};
            if (local.tag!=Parameter && local.tag!=Local) return;
            parameters+=local.tag==Parameter;
            if (local.invalid || local.declaration || local.scoped) return;
            try {
                const auto &origin=declaration.origin(local);
                const auto name=view.name(local.name.form ? local : origin);
                if (identifier(name)) project(local.type ? local.type : origin.type,name,
                    local.tag==Parameter ? RecordBinding::Parameter : RecordBinding::Local);
            } catch (const Unavailable &) {}
        });
        // Declaration-only parameters are common in an out-of-class body.
        // Only use that list when the concrete scope supplied no parameter.
        if (!parameters && source.offset!=function.offset)
            view.children(source,[&](const Die &param) {
                if (++declarations>RecordLayoutLimits::declarations || result.size()>=RecordLayoutLimits::objects)
                    throw Unavailable{};
                if (param.tag==Parameter && !param.invalid && identifier(view.name(param)))
                    project(param.type,view.name(param),RecordBinding::Parameter);
            });
    } catch (const Unavailable &) {}
    return result;
}

std::string DebugTypes::ReturnHint::description() const {
    std::string text=source==Source::MsExport ? "MSVC export return " :
                     source==Source::Pdb ? "PDB return " : "DWARF return ";
    switch (kind) {
        case Kind::Void: return text+"void";
        case Kind::Boolean: return text+"bool";
        case Kind::Pointer: return text+"pointer";
        case Kind::Reference: return text+"reference";
        case Kind::Float: return text+"f"+std::to_string(bits);
        case Kind::Signed: return text+"i"+std::to_string(bits);
        case Kind::Unsigned: return text+"u"+std::to_string(bits);
        default: return {};
    }
}
std::optional<DebugTypes::Function> DebugTypes::lookup(const Image &image,std::uint32_t entry,ReturnHint *hint,
                                                        Locals *locals,bool register_inputs,EntryEvidence *evidence) {
    if (hint) *hint={};
    if (locals) *locals={};
    if (evidence) *evidence=state ? EntryEvidence::Uncertain : EntryEvidence::Unavailable;
    if (!state || state->index_unreadable) return {};
    const auto code=image.at(entry,true);
    try {
        const auto [selected,function,range]=state->body(image,entry,code.size(),evidence);
        if (!selected) return {};
        Unit view(*selected);
        Builder builder{view,state->layouts,{},{}};
        builder.register_inputs=register_inputs && image.is_elf();
        // Require the PE runtime extent and DWARF body to agree exactly.
        builder.win64_inputs=hint && locals && !image.symbols && image.pe.pe64 && image.pe.machine==0x8664 &&
                             range && function->size==range->second-entry;
        try {
            auto result=builder.build(*function,entry,image.sysv_abi());
            if (function->split) {
                const auto &expected=result.linkage ? *result.linkage : result.result.name;
                auto label=image.export_label(entry,512);
                if (label.empty() && image.coff) label=image.coff_label(entry,512);
                require(!expected.empty() && label==expected);
            }
            if (builder.sysv_stack) {
                require(range && function->size==range->second-entry);
                verify_entry_cfa(elf_frame(image,entry,range->second),function->size);
            }
            if (result.constructor || result.destructor) {
                require(range && function->size==range->second-entry &&
                        (image.is_elf() || (builder.checked_win64 && !image.vectorcall_entry(entry))));
                const auto &raw=*result.linkage;
                require(image.export_rva(raw)==entry);
                if (image.export_label(entry,256)!=raw) {
                    // Two names may describe the same base/complete
                    // implementation. Require exactly that pair and
                    // independently resolve both to this function.
                    auto other=raw;
                    other[builder.lifetime]=raw[builder.lifetime]=='1' ? '2' : '1';
                    if (image.is_elf()) {
                        const auto [a,b]=image.symbols->load(image).alias_pair(entry);
                        require((a==raw && b==other) || (b==raw && a==other));
                    } else require(image.export_aliases(entry).size()==2);
                    require(image.export_rva(other)==entry);
                }
                if (builder.checked_win64 && result.parameters.size()>4)
                    state->sections.frames.verify_entry(function->start,function->size);
            } else if (builder.checked_win64 || !result.packed_result.empty()) {
                require(result.linkage && !result.linkage->empty() && image.export_label(entry,256)==*result.linkage &&
                        !image.vectorcall_entry(entry));
                if (result.parameters.size()+result.hidden_result>4 || !result.result_member.empty())
                    state->sections.frames.verify_entry(function->start,function->size);
                if (!result.result_member.empty() && result.parameters.size()==1)
                    exclude_second_input(code.first(function->size));
                if (!result.packed_result.empty())
                    require(packed_leaf(code.first(function->size),!result.parameters.empty(),builder.packed_float));
            } else if (result.hidden_result || result.result.type=="f32" || result.result.type=="f64") {
                const auto raw=image.export_label(entry,256);
                require(!raw.empty() && raw==(result.linkage ? *result.linkage : result.result.name));
            } else if (!result.result_member.empty() || member_operator(result.result.name).inputs ||
                       result.template_receiver)
                require(result.linkage && !result.linkage->empty() && image.export_label(entry,256)==*result.linkage);
            if (locals) {
                try { *locals=builder.local_pointers(*function,result); }
                catch (const Unavailable &) {} // optional variable locations
                try { builder.stack_slots(image,*function,result,*locals,state->sections.frames); }
                catch (const Unavailable &) { locals->slots.clear(); }
                // Keep the conflict even if no named local survived.
                if (builder.input_conflict)
                    locals->input_conflict=std::none_of(result.parameters.begin(),result.parameters.end(),
                        [](const auto &p){return p.type.ends_with('*') || p.type.ends_with('&');});
            }
            // Store both the CU start and the relative DIE. A nested lookup
            // may have switched or evicted the owning unit before fields().
            const U64 base=selected->data.data()-state->sections.info.data();
            for (auto &member:result.members) if (member.union_id)
                member.union_id=base<PdbTypes::union_tag/unit_span ? base*unit_span+member.union_id : 0;
            return result;
        } catch (const Unavailable &) {
            if (hint && !function->split) *hint=builder.result_hint(view.at(function->index),image,entry);
            return {};
        }
    } catch (const Unavailable &) {
        // Retain the distinction between a missing source and a failed
        // index while avoiding repeated attempts to read malformed data.
        if (!state->ranges) state->index_unreadable=true;
        return {};
    }
}
std::string DebugTypes::alternatives(std::uint64_t id,unsigned within,unsigned bits) const {
    if (!state || !bits || bits%8 || bits>64) return {};
    try {
        if (!state->ranges) return {};
        const auto base=id/unit_span;
        const auto fallback=state->ranges->empty() && !state->roots_checked;
        for (const auto &source:state->load(fallback ? absent : base)) {
            if (static_cast<U64>(source.data.data()-state->sections.info.data())!=base) continue;
            Unit unit(source);
            const auto &die=unit.get(static_cast<U32>(id%unit_span));
            require(die.tag==Union && !die.declaration && !die.invalid);
            UnionNames names{unit,bits/8};
            names.collect(die,within);
            return std::move(names.choices.names);
        }
    } catch (const Unavailable &) {}
    return {};
}
} // namespace dfa::native
