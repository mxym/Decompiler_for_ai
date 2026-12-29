#include "native_dispatch_targets.hpp"
#include "native_callback_lanes.hpp"
#include "native_project.hpp"
#include "native_function.hpp"
#include "native_xref_decode.hpp"
#include <bit>
#include <bitset>
#include <tuple>
#include <map>

namespace dfa::native {
struct Image::DispatchCatalog {
    struct Table {
        std::uint32_t address,meta,count;
        std::int64_t top;
        std::string type;
        std::uint32_t hierarchy; // MSVC hierarchy RVA, zero for Itanium
        bool subobject=false;
    };
    std::vector<Table> tables;
    // Primary address point and _M_destroy slot for the GNU atomic policy.
    // These mappings are conditional on the actual vptr at dispatch.
    std::vector<std::pair<std::uint32_t,std::uint32_t>> release;
    // Only retain relocation addresses for images with named exports.
    // Descriptor queries read selected fields, never scan a writable section.
    std::vector<std::uint32_t> relocated;
    using Layout=std::array<std::uint16_t,3>;
    using Rows=std::vector<std::pair<std::uint32_t,std::uint32_t>>;
    // Cache the exported records by header offset. Many methods share
    // that prefix, including methods reached through a second table.
    mutable std::map<std::uint16_t,Rows> descriptor_bases;
    mutable std::map<Layout,Rows> descriptors;
    struct Binding {
        std::uint32_t caller,call,table;
        bool operator==(const Binding &) const = default;
    };
    struct Installation { std::uint32_t object,field,table,store; };
    mutable std::once_flag installs_once;
    mutable std::vector<Installation> installs;
    mutable std::once_flag bindings_once;
    mutable std::map<std::pair<std::uint32_t,std::uint32_t>,std::vector<Binding>> bindings;
    mutable std::map<std::array<std::uint32_t,4>,Rows> field_rows;
    mutable std::once_flag release_once;
    mutable std::string release_tail;
    // Reused for every displayed method in a session. Compact pairs avoid
    // a scan of all virtual slots (or all pairs of primary/secondary tables).
    std::vector<std::pair<std::uint32_t,std::uint32_t>> owners;
    // Static type -> matching vtable address points, including secondary
    // bases. Keys are descriptor RVAs, never demangled display strings.
    std::vector<std::pair<std::uint32_t,std::uint32_t>> views;
    std::map<std::pair<bool,std::string>,std::uint32_t> names;
    std::map<std::pair<std::uint32_t,std::uint32_t>,std::uint32_t> subobjects;
    // (complete type, static subobject offset, displacement slot) -> address point
    std::map<std::tuple<std::uint32_t,std::uint32_t,std::int32_t>,std::uint32_t> virtual_bases;
    // DWARF member types have unqualified spellings. Keep only
    // unambiguous identities. Batch assembly can query this concurrently.
    mutable std::map<std::string_view,std::uint32_t> members;
    mutable std::mutex debug_mutex;
    mutable std::unique_ptr<DebugTypes> debug;
    mutable std::unique_ptr<PdbTypes> pdb;
    mutable std::once_flag members_once;
    mutable std::uint32_t parameter_entry=UINT32_MAX;
    mutable std::array<std::uint32_t,6> parameter_types{};
};

namespace xref {
namespace {
using Table=Image::DispatchCatalog::Table;
using View=std::string_view;

// Only read the relocation directory, never search every data page for
// pointer-sized integers. An initializer query only needs a single page.
template<class Visit>
bool relocation_entries(const Image &image,std::uint32_t first,std::uint32_t last,Visit visit) {
    const auto &dir=image.xref_dirs.relocations;
    if (image.symbols || !dir.present || dir.size>(4u<<20)) return false;
    auto bytes=image.at(dir.rva);
    if (bytes.size()<dir.size) return false;
    bytes=bytes.first(dir.size);
    while (!bytes.empty()) {
        if (bytes.size()<8) return false;
        const auto page=load_word<std::uint32_t>(bytes.data());
        const auto size=load_word<std::uint32_t>(bytes.data()+4);
        if ((page&4095) || size<8 || size>bytes.size() || (size&3)) return false;
        if (page>=first && page<=last) {
            for (unsigned i=8;i<size;i+=2) {
                const auto entry=load_word<std::uint16_t>(bytes.data()+i);
                const auto type=entry>>12;
                if (type && !visit(page+(entry&4095),type)) return false;
                if (type==4) {
                    if (i+4>size) return false;
                    i+=2;
                }
            }
        }
        bytes=bytes.subspan(size);
    }
    return true;
}

template<class Visit>
bool relocations(const Image &image,std::uint32_t wanted,Visit visit) {
    return relocation_entries(image,wanted&~4095u,wanted ? wanted&~4095u : UINT32_MAX,
        [&](std::uint32_t ip,unsigned type) {
            if (type==10) visit(ip);
            return true;
        });
}

// Preserve the full namespace when comparing encoded names. Unsupported
// template, operator and substitution forms are deliberately left alone.
bool component(View &s,std::string &name) {
    if (s.empty() || s.front()<'1' || s.front()>'9') return false;
    unsigned n=0;
    while (!s.empty() && s.front()>='0' && s.front()<='9') {
        n=n*10+(s.front()-'0');
        if (n>96) return false;
        s.remove_prefix(1);
    }
    if (n>s.size() || s.substr(0,n).find_first_not_of("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz_0123456789")!=View::npos)
        return false;
    if (!name.empty()) name+="::";
    name+=s.substr(0,n);
    s.remove_prefix(n);
    return true;
}
std::string type_name(View s) {
    const bool nested=s.starts_with('N');
    if (nested) s.remove_prefix(1);
    std::string name;
    if (!component(s,name)) return {};
    if (nested) {
        while (!s.empty() && s.front()!='E' && s.front()!='I')
            if (!component(s,name)) return {};
    }
    // A single literal int template argument has an exact, injective
    // spelling. Never merge arbitrary specializations under a common name.
    if (s.starts_with("ILi")) {
        s.remove_prefix(3);
        const bool negative=s.starts_with('n');
        if (negative) s.remove_prefix(1);
        const auto digits=s.find_first_not_of("0123456789");
        if (!digits || digits>10 || s.substr(digits,2)!="EE" || (s[0]=='0' && (negative || digits>1))) return {};
        std::uint32_t number=0;
        const auto parsed=std::from_chars(s.data(),s.data()+digits,number);
        if (parsed.ec!=std::errc{} || number>2147483647u+unsigned(negative)) return {};
        name+=negative ? "<-" : "<";
        name.append(s.substr(0,digits));
        name+=">";
        s.remove_prefix(digits+2);
    }
    if (nested ? s!="E" : !s.empty()) return {};
    return name;
}
struct Method {
    std::string owner,argument;
    bool microsoft=false,member=false,free=false;
};
// Accept plain x64 MSVC member and free functions. Exclude class returns
// (possible hidden result address), special members and ambiguous templates.
Method ms_signature(View s) {
    if (!s.starts_with('?') || s.starts_with("??") || s.find('$')!=s.npos) return {};
    const auto split=s.find("@@");
    if (split==s.npos || !s.ends_with('Z')) return {};
    std::vector<View> parts;
    auto path=s.substr(1,split-1);
    while (!path.empty()) {
        const auto n=path.find('@');
        const auto item=path.substr(0,n);
        if (item.empty() || parts.size()>=12 ||
            item.find_first_not_of("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz_0123456789")!=item.npos)
            return {};
        parts.push_back(item);
        if (n==path.npos) break;
        path.remove_prefix(n+1);
    }
    s.remove_prefix(split+2);
    if (s.size()<5 || parts.empty()) return {};
    Method result;
    result.microsoft=true;
    if (View("AEIMQU").find(s[0])!=s.npos && s[1]=='E' && s[2]>='A' && s[2]<='D' && s[3]=='A' &&
        parts.size()>1) {
        result.member=true;
        for (auto i=parts.size();i>1;--i) {
            if (!result.owner.empty()) result.owner+="::";
            result.owner+=parts[i-1];
        }
        s.remove_prefix(4);
    } else if (View("YCKS").find(s[0])!=s.npos && s[1]=='A') {
        result.free=true;
        s.remove_prefix(2);
    } else return {};
    if (s.empty()) return {};
    if (View("XCDEFGHIJKMN").find(s.front())!=s.npos) s.remove_prefix(1);
    else if (s.starts_with("_N") || s.starts_with("_J") || s.starts_with("_K")) s.remove_prefix(2);
    else return {};
    if (s.size()<7 || View("APQR").find(s[0])==s.npos || s[1]!='E' || s[2]<'A' || s[2]>'D' ||
        (s[3]!='V' && s[3]!='U')) return result;
    s.remove_prefix(4);
    std::string qualified;
    for (unsigned depth=0;depth<12 && !s.empty();++depth) {
        if (s.front()=='@') {
            result.argument=std::move(qualified);
            break;
        }
        View item;
        if (s.front()>='0' && s.front()<='9') {
            const auto index=static_cast<unsigned>(s.front()-'0');
            if (index>=parts.size()) return result;
            item=parts[index];
            s.remove_prefix(1);
        } else {
            const auto n=s.find('@');
            if (!n || n==s.npos) return result;
            item=s.substr(0,n);
            if (item.find_first_not_of("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz_0123456789")!=item.npos)
                return result;
            s.remove_prefix(n+1);
        }
        qualified=std::string(item)+(qualified.empty() ? "" : "::"+qualified);
    }
    return result;
}
Method signature(View s) {
    if (s.starts_with('?')) return ms_signature(s);
    if (!s.starts_with("_Z")) return {};
    s.remove_prefix(2);
    std::vector<std::string> parts;
    std::string name;
    Method result;
    if (s.starts_with('N')) {
        s.remove_prefix(1);
        if (s.starts_with('K')) {
            result.member=true; // a const-qualified method cannot be static
            s.remove_prefix(1);
        }
        while (!s.empty() && s.front()!='E') {
            if (!component(s,name) || parts.size()>=12) return {};
            parts.push_back(name);
        }
        if (s.empty() || parts.size()<2) return {};
        s.remove_prefix(1);
        parts.pop_back();
        result.owner=parts.back();
    } else {
        if (!component(s,name)) return {};
        result.free=true;
    }
    if (!s.starts_with('P') && !s.starts_with('R')) return result;
    s.remove_prefix(1);
    if (s.starts_with('K')) s.remove_prefix(1);
    const bool nested=s.starts_with('N');
    if (nested) s.remove_prefix(1);
    name.clear();
    if (s.starts_with('S')) {
        s.remove_prefix(1);
        unsigned index=0;
        if (!s.empty() && s.front()>='0' && s.front()<='9') {
            index=1+s.front()-'0';
            s.remove_prefix(1);
        }
        if (!s.starts_with('_') || index>=parts.size()) return result;
        s.remove_prefix(1);
        name=parts[index];
    } else if (!component(s,name)) return result;
    if (nested) {
        while (!s.empty() && s.front()!='E')
            if (!component(s,name)) return result;
        if (s.empty()) return result;
    } else if (s.starts_with('I')) return result;
    result.argument=name;
    return result;
}

// ELF vtables and RTTI commonly reside in the relro part of a writable
// PT_LOAD. Their symbol-backed words are usable for conditional views
// only. The ordinary pointer loader intentionally ignores those words.
bool layout_storage(const Image &image,std::uint32_t at,std::uint32_t bytes) {
    if (image.readonly_section(at,bytes)) return true;
    return image.is_elf() && elf_relro(image,at,bytes) && image.at(at).size()>=bytes && image.at(at,true).empty();
}
bool layout_raw(const Image &image,std::uint32_t at,std::uint32_t bytes) {
    return !image.is_elf() || elf_unrelocated(image,at,bytes);
}
std::optional<std::uint32_t> layout_pointer(const Image &image,FilePointers &slots,std::uint32_t at,
                                             ElfClassBinding::Kind kind) {
    if (image.is_elf()) {
        if (const auto *b=elf_class_binding(image,at)) {
            if (b->kind!=kind || !b->target) return {};
            return b->target;
        }
    }
    return kind==ElfClassBinding::Method ? slots.get(at) : slots.mapped(at);
}

enum class ClassKind { Plain, Single, Multiple };
View class_encoding(const Image &image,FilePointers &slots,std::uint32_t meta,ClassKind &kind) {
    if (!layout_storage(image,meta,16)) return {};
    const auto string=layout_pointer(image,slots,meta+8,ElfClassBinding::TypeName);
    if (!string) return {};
    if (image.is_elf()) {
        const auto *vptr=elf_class_binding(image,meta);
        if (!vptr) return {};
        switch (vptr->kind) {
        case ElfClassBinding::Single: kind=ClassKind::Single; break;
        case ElfClassBinding::Multiple: kind=ClassKind::Multiple; break;
        case ElfClassBinding::Plain: kind=ClassKind::Plain; break;
        default: return {};
        }
    } else {
        const auto vptr=slots.mapped(meta);
        if (!vptr || *vptr<16) return {};
        const auto label=image.import_slot_name(*vptr-16);
        if (label.ends_with("!_ZTVN10__cxxabiv120__si_class_type_infoE")) kind=ClassKind::Single;
        else if (label.ends_with("!_ZTVN10__cxxabiv121__vmi_class_type_infoE")) kind=ClassKind::Multiple;
        else if (label.ends_with("!_ZTVN10__cxxabiv117__class_type_infoE")) kind=ClassKind::Plain;
        else return {};
    }
    auto bytes=image.at(*string);
    bytes=bytes.first(std::min<std::size_t>(bytes.size(),512));
    const auto end=std::find(bytes.begin(),bytes.end(),0);
    if (end==bytes.end()) return {};
    const auto count=static_cast<std::size_t>(end-bytes.begin());
    if (!image.readonly_section(*string,count+1) || !layout_raw(image,*string,static_cast<std::uint32_t>(count+1))) return {};
    return {reinterpret_cast<const char *>(bytes.data()),count};
}

std::string class_name(const Image &image,FilePointers &slots,std::uint32_t meta,ClassKind &kind) {
    return type_name(class_encoding(image,slots,meta,kind));
}

// Keep the policy argument intact. The single-inheritance descriptors link
// the concrete class, the count base and its mutex base at offset zero.
bool atomic_control_block(const Image &image,FilePointers &slots,std::uint32_t meta) {
    constexpr std::pair<View,ClassKind> chain[]{
        {"St16_Sp_counted_baseILN9__gnu_cxx12_Lock_policyE2EE",ClassKind::Single},
        {"St11_Mutex_baseILN9__gnu_cxx12_Lock_policyE2EE",ClassKind::Plain}};
    for (const auto &[expected,layout]:chain) {
        if (!image.readonly_section(meta,24)) return false;
        const auto base=slots.mapped(meta+16);
        if (!base || *base==meta) return false;
        ClassKind kind;
        if (class_encoding(image,slots,*base,kind)!=expected || kind!=layout) return false;
        meta=*base;
    }
    return true;
}

std::string ms_type(const Image &image,std::uint32_t type) {
    const auto bytes=image.at(type);
    if (bytes.size()<=16 || !load_word<std::uint64_t>(bytes.data()) || load_word<std::uint64_t>(bytes.data()+8))
        return {};
    const auto name=bytes.subspan(16,std::min<std::size_t>(bytes.size()-16,257));
    const auto end=std::find(name.begin(),name.end(),0);
    if (end==name.end()) return {};
    return msvc_class_name({reinterpret_cast<const char *>(name.data()),static_cast<std::size_t>(end-name.begin())});
}

// On x64 MSVC the word before the first virtual method points to
// a complete object locator. Validate the RVA chain back to the same
// type via the first base descriptor, not just a name near code pointers.
std::string msvc_table(const Image &image,std::uint32_t locator,std::uint32_t &meta,std::int64_t &top,
                       std::uint32_t &class_hierarchy) {
    if (!image.readonly_section(locator,24)) return {};
    const auto *p=image.at(locator).data();
    auto word=[](const std::uint8_t *ptr) { return load_word<std::uint32_t>(ptr); };
    if (word(p)!=1 || word(p+20)!=locator || word(p+8)) return {};
    const auto offset=word(p+4),type=word(p+12),hierarchy=word(p+16);
    if (offset>(1u<<24) || !type || !hierarchy || !image.readonly_section(hierarchy,16)) return {};
    const auto *h=image.at(hierarchy).data();
    const auto bases=word(h+8),array=word(h+12);
    if (word(h) || (word(h+4)&~7u) || !bases || bases>4096 || !array ||
        !image.readonly_section(array,bases*4)) return {};
    const auto first=word(image.at(array).data());
    if (!first || !image.readonly_section(first,24)) return {};
    const auto *b=image.at(first).data();
    if (word(b)!=type || word(b+4)!=bases-1 || word(b+8) || word(b+12)!=UINT32_MAX || word(b+16)) return {};
    if ((word(b+20)&0x40) && (!image.readonly_section(first,28) || word(b+24)!=hierarchy)) return {};
    auto result=ms_type(image,type);
    if (result.empty()) return {};
    meta=type;
    class_hierarchy=hierarchy;
    top=-std::int64_t(offset);
    return result;
}

struct Base {
    std::uint32_t meta,offset;
    std::string name;
    ClassKind kind=ClassKind::Plain;
    std::int32_t slot=0;
    std::uint32_t source=0;
};

// The MSVC base array is already flattened. Its PMDs are relative to
// the complete object. numContainedBases also bounds every nested subtree.
bool ms_bases(const Image &image,const Table &table,std::vector<Base> &out,unsigned &fuel) {
    auto word=[](const std::uint8_t *ptr) { return load_word<std::uint32_t>(ptr); };
    const auto *h=image.at(table.hierarchy).data();
    const auto count=word(h+8);
    if (count>fuel) return false;
    fuel-=count;
    const auto *array=image.at(word(h+12)).data();
    struct Subtree { unsigned end; bool visible; };
    std::vector<Subtree> parents{{count,true}};
    std::uint32_t dynamic_base=0;
    for (unsigned i=1;i<count;++i) {
        while (parents.back().end<=i) parents.pop_back();
        const auto record=word(array+i*4);
        if (!record || !image.readonly_section(record,24)) return false;
        const auto *b=image.at(record).data();
        const auto meta=word(b),size=word(b+4),offset=word(b+8),flags=word(b+20);
        if (!meta || meta==table.meta || size>=parents.back().end-i) return false;
        // Virtual inheritance uses vbptr/vbtable lookups. Neither a PMD
        // alone nor an unrelated vtable at a similar offset proves it.
        const bool visible=parents.back().visible && !(flags&~0x40u) && word(b+12)==UINT32_MAX &&
                           !word(b+16) && offset<=(1u<<24) && !(offset&7);
        if (size) parents.push_back({i+1+size,visible});
        const auto vbptr=word(b+12),slot=word(b+16);
        const bool dynamic=table.top && !size && parents.back().visible && (flags&~0x40u)==0x10 &&
                           !offset && vbptr<=1u<<24 && !(vbptr&7) && slot && slot<=4096 && !(slot&3);
        if (table.top && vbptr!=UINT32_MAX && !dynamic) return false;
        if (!visible && !dynamic) continue;
        if (flags&0x40) {
            if (!image.readonly_section(record,28)) return false;
            const auto hierarchy=word(b+24);
            if (!hierarchy || !image.readonly_section(hierarchy,16)) return false;
            const auto *desc=image.at(hierarchy).data();
            if (word(desc) || (word(desc+4)&~7u) || word(desc+8)!=size+1 ||
                !image.readonly_section(word(desc+12),4)) return false;
            const auto self=word(image.at(word(desc+12)).data());
            if (!self || !image.readonly_section(self,24) || word(image.at(self).data())!=meta) return false;
        }
        auto name=ms_type(image,meta);
        if (name.empty()) return false;
        if (dynamic) {
            // Caller has already required one address point for this
            // complete type. Additionally require exactly one distinct
            // virtual base. Multiple paths through a diamond may name it.
            if ((dynamic_base && dynamic_base!=meta) || -table.top<=vbptr) return false;
            dynamic_base=meta;
            out.push_back({meta,static_cast<std::uint32_t>(-table.top),std::move(name),ClassKind::Plain,
                           static_cast<std::int32_t>(slot),vbptr});
        } else if (!table.top) out.push_back({meta,offset,std::move(name)});
    }
    return true;
}

// Itanium class metadata uses direct bases. Only public, nonvirtual
// offsets compose by addition. Virtual paths need a separately verified
// address point and offset word. Bound both the per-type and image work,
// so a graph with cycles or repeated diamonds cannot expand indefinitely.
bool gnu_bases(const Image &image,FilePointers &slots,const Image::DispatchCatalog &catalog,
               const Table &table,std::vector<Base> &out,unsigned &fuel) {
    ClassKind kind;
    if (class_name(image,slots,table.meta,kind).empty()) return false;
    for (std::size_t i=0;i<=out.size();++i) {
        const auto meta=i ? out[i-1].meta : table.meta;
        const auto offset=i ? out[i-1].offset : 0;
        const auto layout=i ? out[i-1].kind : kind;
        if (layout==ClassKind::Plain) continue;
        if (!layout_storage(image,meta,24)) return false;
        const auto *p=image.at(meta).data();
        const bool multiple=layout==ClassKind::Multiple;
        const auto count=multiple ? load_word<std::uint32_t>(p+20) : 1u;
        if (!count || count>fuel || count>256-out.size() ||
            (multiple && ((load_word<std::uint32_t>(p+16)&~3u) || !layout_storage(image,meta,24+16*count) ||
                          !layout_raw(image,meta+16,8))))
            return false;
        fuel-=count;
        for (unsigned j=0;j<count;++j) {
            if (multiple && !layout_raw(image,meta+32+j*16,8)) return false;
            const auto flags=multiple ? load_word<std::uint64_t>(p+32+j*16) : UINT64_C(2);
            if ((flags&254)!=2 || (flags&0x700)) continue;
            auto delta=std::bit_cast<std::int64_t>(flags)>>8;
            std::int32_t distance=0;
            if (flags&1) {
                // A public virtual base names a negative word in the
                // vtable of the current subobject. The word, not the
                // encoded offset in __vmi_class_type_info, moves 'this'.
                const auto it=catalog.subobjects.find({table.meta,offset});
                if (it==catalog.subobjects.end() || it->second==UINT32_MAX || delta>-24 || delta< -4096) continue;
                const auto &src=catalog.tables[it->second];
                if (src.hierarchy || -delta>src.address) continue;
                distance=static_cast<std::int32_t>(delta);
                const auto at=static_cast<std::uint32_t>(src.address+delta);
                if (!layout_storage(image,at,8) || !layout_raw(image,at,8)) continue;
                delta=load_word<std::int64_t>(image.at(at).data());
            }
            if (delta < -std::int64_t(offset) || delta>(1<<24)-std::int64_t(offset) || delta%8) continue;
            const auto base=layout_pointer(image,slots,meta+(multiple ? 24+j*16 : 16),ElfClassBinding::TypeInfo);
            if (!base || *base==meta || *base==table.meta) return false;
            ClassKind base_kind;
            auto name=class_name(image,slots,*base,base_kind);
            if (name.empty()) return false;
            out.push_back({*base,static_cast<std::uint32_t>(offset+delta),std::move(name),base_kind,distance,offset});
        }
    }
    return true;
}

void index_types(const Image &image,FilePointers &slots,Image::DispatchCatalog &catalog) {
    auto remember=[&](bool ms,const std::string &name,std::uint32_t meta) {
        if (name.find("<...>")!=name.npos) return; // An abbreviated template is not a unique name.
        auto [it,inserted]=catalog.names.emplace(std::pair{ms,name},meta);
        if (!inserted && it->second!=meta) it->second=0;
    };
    for (std::uint32_t id=0;id<catalog.tables.size();++id) {
        auto &t=catalog.tables[id];
        auto [it,inserted]=catalog.subobjects.emplace(std::pair{t.meta,static_cast<std::uint32_t>(-t.top)},id);
        if (!inserted) it->second=UINT32_MAX;
        remember(t.hierarchy!=0,t.type,t.meta);
        if (!t.top) catalog.views.emplace_back(t.meta,id);
    }
    unsigned fuel=131072;
    std::vector<Base> bases;
    for (const auto &[key,id]:catalog.subobjects) {
        if (id==UINT32_MAX || !fuel) continue;
        const auto &t=catalog.tables[id];
        if (key.second) {
            if (!t.hierarchy) continue;
            // Some MSVC layouts have a vbptr at zero and only the
            // virtual base owns a vfptr. Do not guess between siblings.
            const auto first=catalog.subobjects.lower_bound({t.meta,0});
            const auto after=std::next(first);
            if (first->first!=key || (after!=catalog.subobjects.end() && after->first.first==t.meta)) continue;
        }
        bases.clear();
        if (!(t.hierarchy ? ms_bases(image,t,bases,fuel) : gnu_bases(image,slots,catalog,t,bases,fuel))) continue;
        std::sort(bases.begin(),bases.end(),[](const auto &a,const auto &b){return a.meta<b.meta;});
        for (std::size_t i=0,last;i<bases.size();i=last) {
            const auto &b=bases[i];
            last=i+1;
            bool unique=true;
            while (last<bases.size() && bases[last].meta==b.meta) {
                unique&=b.slot && bases[last].slot && bases[last].offset==b.offset;
                ++last;
            }
            if (!unique) continue;
            const auto it=catalog.subobjects.find({t.meta,b.offset});
            if (it==catalog.subobjects.end() || it->second==UINT32_MAX) continue;
            auto &sub=catalog.tables[it->second];
            if (sub.hierarchy!=t.hierarchy) continue;
            for (auto j=i;j<last;++j) if (bases[j].slot) {
                auto [row,fresh]=catalog.virtual_bases.emplace(std::tuple{t.meta,bases[j].source,bases[j].slot},it->second);
                if (!fresh && row->second!=it->second) row->second=UINT32_MAX;
            }
            sub.subobject=true;
            remember(t.hierarchy!=0,b.name,b.meta);
            catalog.views.emplace_back(b.meta,it->second);
        }
    }
    std::sort(catalog.views.begin(),catalog.views.end());
}

void collect(const Image &image,FilePointers &slots) {
    auto catalog=std::make_shared<Image::DispatchCatalog>();
    std::vector<std::uint32_t> cells;
    if (image.is_elf()) {
        const auto bindings=elf_class_bindings(image);
        if (std::none_of(bindings.begin(),bindings.end(),[](const auto &b) {
            return b.kind==ElfClassBinding::Plain || b.kind==ElfClassBinding::Single || b.kind==ElfClassBinding::Multiple;
        })) return;
        for (const auto &p:elf_relative_pointers(image)) if (p.relro) cells.push_back(p.slot);
        for (const auto &b:bindings)
            if (b.kind==ElfClassBinding::Method || b.kind==ElfClassBinding::TypeInfo) cells.push_back(b.slot);
    } else if (!relocations(image,0,[&](auto addr){if (!(addr&7)) cells.push_back(addr);})) return;
    if (!std::is_sorted(cells.begin(),cells.end())) std::sort(cells.begin(),cells.end());
    for (std::size_t i=1;i<cells.size() && catalog->tables.size()<16384;++i) {
        const auto addr=cells[i];
        if (addr<8 || cells[i-1]!=addr-8 || !layout_storage(image,addr-8,16)) continue;
        const auto header=layout_pointer(image,slots,addr-8,ElfClassBinding::TypeInfo);
        if (!header || !layout_storage(image,*header,16)) continue;
        const auto first=layout_pointer(image,slots,addr,ElfClassBinding::Method);
        if (!first) continue;
        std::uint32_t meta=*header;
        std::int64_t top=0;
        std::uint32_t hierarchy=0;
        ClassKind kind;
        std::string name;
        if (!image.is_elf() && load_word<std::uint32_t>(image.at(*header).data())==1)
            name=msvc_table(image,*header,meta,top,hierarchy);
        else if (addr>=16 && layout_storage(image,addr-16,24) && layout_raw(image,addr-16,8)) {
            top=load_word<std::int64_t>(image.at(addr-16).data());
            if (top>0 || top<-(1<<24) || (top&7)) continue;
            const auto encoding=class_encoding(image,slots,meta,kind);
            if (!image.is_elf() && !top && !encoding.empty() && kind==ClassKind::Single && i+3<cells.size() &&
                cells[i+1]==addr+8 && cells[i+2]==addr+16 && cells[i+3]==addr+24 &&
                image.readonly_section(addr,32) && atomic_control_block(image,slots,meta) &&
                slots.get(addr+8) && slots.get(addr+16)) {
                if (const auto destroy=slots.get(addr+24))
                    catalog->release.emplace_back(addr,*destroy);
            }
            name=type_name(encoding);
        }
        if (name.empty()) continue;
        const auto id=static_cast<std::uint32_t>(catalog->tables.size());
        catalog->owners.emplace_back(*first,id);
        unsigned count=1;
        while (i+count<cells.size() && count<4096 && std::uint64_t(addr)+8*count==cells[i+count]) {
            const auto target=layout_pointer(image,slots,cells[i+count],ElfClassBinding::Method);
            if (!target) break;
            catalog->owners.emplace_back(*target,id);
            ++count;
        }
        catalog->tables.push_back({addr,meta,count,top,std::move(name),hierarchy});
        i+=count-1;
    }
    std::sort(catalog->owners.begin(),catalog->owners.end());
    catalog->owners.erase(std::unique(catalog->owners.begin(),catalog->owners.end()),catalog->owners.end());
    index_types(image,slots,*catalog);
    if (image.xref_dirs.exports.present) catalog->relocated=std::move(cells);
    image.dispatch_catalog=std::move(catalog);
}

// Group inherited implementations by their actual slot value. Otherwise
// many classes sharing one implementation can hide a different override.
struct Candidates {
    struct Choice {
        std::uint32_t target;
        std::array<std::uint32_t,3> tables;
        unsigned count;
    };
    std::vector<Choice> choices;
    bool limited=false;
    void add(std::uint32_t target,std::uint32_t table) {
        for (auto &choice:choices) if (choice.target==target) {
            for (unsigned i=0;i<choice.count;++i) if (choice.tables[i]==table) return;
            if (choice.count<choice.tables.size()) choice.tables[choice.count++]=table;
            else limited=true;
            return;
        }
        if (choices.size()<4) choices.push_back({target,{table},1});
        else limited=true;
    }
    std::string render(const Image::DispatchCatalog &catalog,std::string prefix=" ; if ",
                       std::span<const DispatchMappings::Rows::value_type> rows={},std::uint32_t guard=0) const {
        if (choices.empty()) return {};
        std::size_t covered=0;
        for (const auto &choice:choices) {
            if (choice.target!=choices.front().target) prefix+=", ";
            const auto count=std::count_if(rows.begin(),rows.end(),[&](auto row){return row.second==choice.target;});
            covered+=count;
            if (count>3) prefix+=std::to_string(count)+" vptrs";
            else for (unsigned i=0;i<choice.count;++i) {
                if (i) prefix+=" | ";
                const auto &t=catalog.tables[choice.tables[i]];
                prefix+=t.type;
                if (t.top) prefix+="@+0x"+hex_rva(-t.top);
                const auto named=catalog.names.find({bool(t.hierarchy),t.type});
                if (named==catalog.names.end() || !named->second)
                    prefix+=" (vptr=+0x"+hex_rva(t.address)+")";
            }
            if (guard) prefix+=", +0x"+hex_rva(guard)+" takes +0x"+hex_rva(choice.target);
            else prefix+=" => +0x"+hex_rva(choice.target);
        }
        if (limited && (rows.empty() || covered<rows.size())) prefix+=", ...";
        return prefix;
    }
};

void index_records(const Image::DispatchCatalog &catalog) {
    // The views point into the finalized, immutable name map. Reject
    // short names shared by different types or linkage namespaces.
    std::call_once(catalog.members_once,[&] {
        for (const auto &[key,meta]:catalog.names) {
            const View name=key.second;
            const auto sep=name.rfind("::");
            const auto short_name=sep==name.npos ? name : name.substr(sep+2);
            auto [it,unique]=catalog.members.emplace(short_name,meta);
            if (!unique && it->second!=meta) it->second=0;
        }
    });
}

// The declaration is display evidence, not a candidate source for a CFG
// walk. Batch listings may resolve slots concurrently, so the foreground
// query's mutable debug reader is never borrowed by a worker.
std::uint32_t declared_receiver(const Image &image,const Image::DispatchCatalog &catalog,
                                std::uint32_t entry,unsigned position) {
    if (image.vectorcall_entry(entry) || image.go_code(entry)) return 0;
    index_records(catalog);
    auto resolve=[&](View name) -> std::uint32_t {
        if (name.empty() || name.find_first_of("*&")!=View::npos) return 0;
        if (name.find("::")==View::npos) {
            const auto found=catalog.members.find(name);
            return found!=catalog.members.end() ? found->second : 0;
        }
        const auto a=catalog.names.find({false,std::string(name)});
        const auto b=catalog.names.find({true,std::string(name)});
        if (a!=catalog.names.end()) return b==catalog.names.end() ? a->second : 0;
        return b==catalog.names.end() ? 0 : b->second;
    };
    if (image.project && image.project->typed(entry))
        return resolve(image.project->parameter_record(entry,position));

    std::lock_guard lock(catalog.debug_mutex);
    // One replaceable declaration per image, also for misses. This never
    // changes a caller's node or edge budget. Avoid rebuilding a large
    // class for every virtual method call through the same parameter.
    if (catalog.parameter_entry!=entry) {
        std::array<std::uint32_t,6> parameters{};
        if (!catalog.debug) catalog.debug=std::make_unique<DebugTypes>(image);
        auto declaration=catalog.debug->lookup(image,entry);
        if (!declaration && !image.symbols && image.input_path) {
            if (!catalog.pdb) catalog.pdb=std::make_unique<PdbTypes>(image,*image.input_path);
            declaration=catalog.pdb->lookup(image,entry);
        }
        if (declaration && declaration->entry==entry && !declaration->hidden_result) {
            unsigned index=0;
            for (const auto &p:declaration->parameters) {
                if (image.sysv_abi() && (p.type=="f32" || p.type=="f64")) continue;
                if (index==parameters.size()) break;
                View name=p.type;
                if (name.ends_with('*') || name.ends_with('&'))
                    parameters[index]=resolve(name.substr(0,name.size()-1));
                ++index;
            }
        }
        catalog.parameter_types=parameters;
        catalog.parameter_entry=entry;
    }
    return catalog.parameter_types[position];
}

unsigned receiver_position(const Image &image,int reg) {
    static constexpr int windows[]={1,2,8,9};
    static constexpr int sysv[]={7,6,2,1,8,9};
    const std::span<const int> regs=image.sysv_abi() ? std::span<const int>(sysv) : std::span<const int>(windows);
    return static_cast<unsigned>(std::find(regs.begin(),regs.end(),reg)-regs.begin());
}

std::string virtual_targets(const Image &image,FilePointers &slots,std::uint32_t entry,const DispatchInput &info,
                            DispatchPreview *preview,std::span<const FlowInstruction> ops) {
    const auto position=receiver_position(image,info.receiver);
    if (position>=(image.sysv_abi() ? 6u : 4u) || info.slot<0 || info.slot>=32768 || (info.slot&7) ||
        info.adjustment>(1<<24) || info.adjustment<-(1<<24) || (info.adjustment&7) ||
        (image.symbols ? !image.is_elf() : !image.xref_dirs.relocations.present)) return {};
    auto lookup=[&] {
        auto label=image.export_label(entry,512);
        if (label.empty() && image.coff) label=image.coff_label(entry,512);
        return signature(label);
    };
    std::call_once(image.dispatch_once,[&]{ collect(image,slots); });
    if (!image.dispatch_catalog || image.dispatch_catalog->tables.empty()) return {};
    const bool supplied=image.project && image.project->typed(entry);
    const auto method=!supplied && position<2 ? lookup() : Method{};
    const auto &catalog=*image.dispatch_catalog;
    const auto &tables=catalog.tables;
    const auto &owners=catalog.owners;
    auto it=std::lower_bound(owners.begin(),owners.end(),std::pair{entry,std::uint32_t{0}});
    Candidates result,matches;
    DispatchMappings::Rows rows;
    std::vector<std::uint32_t> normal;
    unsigned budget=128;
    auto render=[&]() {
        if (preview && !rows.empty()) {
            std::sort(rows.begin(),rows.end());
            rows.erase(std::unique(rows.begin(),rows.end()),rows.end());
            std::sort(normal.begin(),normal.end());
            normal.erase(std::unique(normal.begin(),normal.end()),normal.end());
            preview->mappings.own(std::move(rows),{},std::move(normal),info.guard);
            preview->mappings.abi|=info.abi_exclusion;
            preview->mappings.local_elf=image.is_elf();
        }
        auto note=matches.render(catalog," ; if ",{},info.guard);
        if (!preview || (!result.limited && !matches.limited) || preview->mappings.rows.empty()) {
            note+=result.render(catalog);
        } else {
            note+=budget && matches.choices.empty() ? result.render(catalog," ; if ",preview->mappings.rows) : result.render(catalog);
            note+=" ; +0x"+hex_rva(info.site)+"[*]";
        }
        if (image.is_elf() && !note.empty()) note+=" (if locally bound)";
        return note;
    };
    auto emit=[&](std::uint32_t id) {
        const auto &source=tables[id];
        if (info.virtual_slot) {
            const auto offset=info.adjustment-(info.virtual_slot<0 ? source.top : 0);
            if (offset<0 || offset>(1<<24) || bool(source.hierarchy)!=(info.virtual_slot>0)) return;
            const auto pos=catalog.virtual_bases.find({source.meta,static_cast<std::uint32_t>(offset),info.virtual_slot});
            if (pos==catalog.virtual_bases.end() || pos->second==UINT32_MAX) return;
            id=pos->second;
        } else if (info.adjustment) {
            // A secondary thunk may subtract from 'this', or an ordinary
            // method may select a known base at a positive displacement.
            const auto offset=info.adjustment-source.top;
            if (offset<0 || offset>(1<<24)) return;
            const auto pos=catalog.subobjects.find({source.meta,static_cast<std::uint32_t>(offset)});
            if (pos==catalog.subobjects.end() || pos->second==UINT32_MAX) return;
            id=pos->second;
            if (source.hierarchy!=tables[id].hierarchy) return;
        }
        const auto &table=tables[id];
        if ((table.top && !table.subobject) || info.slot/8>=table.count) return;
        const auto target=layout_pointer(image,slots,table.address+static_cast<std::uint32_t>(info.slot),ElfClassBinding::Method);
        if (!target) return;
        if (*target==info.excluded) {
            // Only navigate an already decoded equal arm. A vtable match
            // does not turn the fallback JMP into an edge to that method.
            if (!info.guard || !info.equal_arm || info.equal_arm==info.site) return;
            const auto arm=std::lower_bound(ops.begin(),ops.end(),info.equal_arm,
                [](const auto &op,auto ip){return op.ip<ip;});
            if (arm==ops.end() || arm->ip!=info.equal_arm) return;
            matches.add(info.equal_arm,id);
            if (preview) {
                normal.push_back(table.address);
                rows.emplace_back(table.address,info.equal_arm);
            }
            return;
        }
        result.add(*target,id);
        if (preview) rows.emplace_back(table.address,*target);
    };
    bool method_slot=false;
    for (;it!=owners.end() && it->first==entry;++it) {
        if (!budget) { result.limited=true; break; }
        --budget;
        const auto &table=tables[it->second];
        if (!table.top && table.type==method.owner && method.microsoft==bool(table.hierarchy)) method_slot=true;
        if (!position && !supplied && !method.free) emit(it->second);
    }
    // A qualified Itanium name can denote a static function. Use a
    // second register as the first explicit argument only with evidence
    // for an implicit receiver. Plain C exports need typed metadata.
    const bool member=method.member || method_slot;
    const bool ambiguous=!member && !method.free && !method.argument.empty() &&
                         method.owner!=method.argument;
    const auto &type=position || method.free ? method.argument : method.owner;
    if (info.adjustment<0) return render();
    std::uint32_t meta=0;
    bool derived=false;
    if (!type.empty() && (position ? member : !ambiguous)) {
        const auto found=catalog.names.find({method.microsoft,type});
        if (found==catalog.names.end() || !found->second) return render();
        meta=found->second;
        derived=member || method.free;
    } else {
        meta=declared_receiver(image,catalog,entry,position);
        if (!meta) return render();
        derived=true;
    }
    if (info.virtual_slot>0) {
        const auto dest=catalog.virtual_bases.find({meta,static_cast<std::uint32_t>(info.adjustment),info.virtual_slot});
        if (dest!=catalog.virtual_bases.end() && dest->second!=UINT32_MAX) emit(dest->second);
        return render();
    }
    const auto exact=catalog.subobjects.find({meta,0});
    if (exact!=catalog.subobjects.end() && exact->second!=UINT32_MAX) emit(exact->second);
    const auto &views=catalog.views;
    auto view=std::lower_bound(views.begin(),views.end(),std::pair{meta,std::uint32_t{0}});
    for (;view!=views.end() && view->first==meta;++view) {
        if (!budget) { result.limited=true; break; }
        --budget;
        if (!derived && tables[view->second].meta!=meta) continue;
        emit(view->second);
    }
    return render();
}

// Follow a short factory or checked cast only when its return value
// actually feeds a field dispatch. All results remain conditional on the
// object layout. A call may change a freshly initialized writable object.
std::string returned_receiver(const Image &image,FilePointers &slots,const DispatchInput &info,bool initializing) {
    const auto start=initializing ? info.constructor : info.getter;
    if (image.symbols) return {};
    enum Kind { Unknown, Address, Input, Vptr, TypeInfo, TypeMatch, Cast, MsCast, Forward };
    struct Value { Kind kind; std::uint32_t address,source; };
    struct Path {
        std::uint32_t ip,begin,end,object=0,table=0,match=0,positive=0,input_table=0;
        bool equal=false;
        std::array<Value,16> regs{};
    };
    std::vector<Path> work;
    // A wrapper must either tail-call with the same receiver or return
    // the forwarded result unchanged. Share the original decode budget.
    auto follow=[&](std::uint32_t entry) {
        if (work.size()>=16 || std::any_of(work.begin(),work.end(),[&](const auto &p){return p.begin==entry;}))
            return;
        const auto fn=image.function_range(entry);
        if (!fn || fn->first!=entry) return;
        work.push_back({entry,entry,fn->second});
        work.back().regs[1]={Input};
    };
    follow(start);
    std::vector<std::uint32_t> seen;
    std::string result;
    auto emit=[&](std::uint32_t table,std::string condition) {
        if (seen.size()>=3 || !table || std::uint64_t(table)+info.slot+8>image.pe.image_size ||
            !image.readonly_section(table,static_cast<std::size_t>(info.slot)+8) ||
            std::find(seen.begin(),seen.end(),table)!=seen.end()) return;
        for (unsigned i=0;i<info.slot;i+=8) if (!slots.get(table+i)) return;
        const auto address=slots.get(table+static_cast<std::uint32_t>(info.slot));
        if (!address || *address==info.excluded) return;
        seen.push_back(table);
        result+=result.empty() ? " ; if " : ", ";
        result+=condition+" => +0x"+hex_rva(*address);
    };
    auto id=[](ZydisRegister reg)->unsigned {
        const auto enclosing=ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,reg);
        if (ZydisRegisterGetClass(enclosing)!=ZYDIS_REGCLASS_GPR64) return 16;
        return ZydisRegisterGetId(enclosing);
    };
    auto cast_targets=[&](std::uint32_t meta,std::uint32_t source,bool microsoft=false) {
        std::call_once(image.dispatch_once,[&]{ collect(image,slots); });
        if (!image.dispatch_catalog) return;
        const auto &catalog=*image.dispatch_catalog;
        const auto &views=catalog.views;
        auto first=[&](auto key) {
            return std::lower_bound(views.begin(),views.end(),std::pair{key,std::uint32_t{0}});
        };
        if (!source) {
            // Equality identifies the complete dynamic type but the
            // returned input may still point to a secondary base.
            auto pos=catalog.subobjects.lower_bound({meta,0});
            for (;pos!=catalog.subobjects.end() && pos->first.first==meta && seen.size()<3;++pos) {
                if (pos->second==UINT32_MAX) continue;
                const auto &t=catalog.tables[pos->second];
                if (!t.hierarchy && (!t.top || t.subobject) && info.slot/8<t.count)
                    emit(t.address,t.type+(t.top ? "@+0x"+hex_rva(-t.top) : ""));
            }
            return;
        }
        // A successful dynamic_cast to a base can return an adjusted
        // pointer. Require source and destination in the same complete
        // object and read the slot from the destination subobject only.
        std::vector<std::uint32_t> from;
        for (auto i=first(source);i!=views.end() && i->first==source && from.size()<512;++i)
            from.push_back(catalog.tables[i->second].meta);
        std::sort(from.begin(),from.end());
        for (auto i=first(meta);i!=views.end() && i->first==meta && seen.size()<3;++i) {
            const auto &t=catalog.tables[i->second];
            if (bool(t.hierarchy)==microsoft && info.slot/8<t.count && std::binary_search(from.begin(),from.end(),t.meta))
                emit(t.address,t.type+(t.top ? "@+0x"+hex_rva(-t.top) : ""));
        }
    };
    unsigned fuel=192;
    bool extended=false;
    for (std::size_t n=0;n<work.size() && fuel;++n) {
        auto p=work[n];
        while (fuel && p.ip>=p.begin && p.ip<p.end) {
            // Large constructors may initialize hundreds of members. Pay
            // the extra cost only after observing an actual vptr candidate.
            if (!extended && initializing && p.input_table) { fuel+=320; extended=true; }
            --fuel;
            const auto ip=p.ip;
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT];
            if (!intel_decoder().read_data(image.at(ip,true),ins,ops) || p.end-ip<ins.length) break;
            p.ip+=ins.length;
            const auto m=ins.mnemonic;
            const auto cat=ins.meta.category;
            if (cat==ZYDIS_CATEGORY_RET) {
                const auto value=p.regs[0];
                if (p.input_table && (initializing || value.kind==Input))
                    emit(p.input_table,"vptr=+0x"+hex_rva(p.input_table));
                if (initializing) break;
                if (value.kind==Address && value.address==p.object && p.table)
                    emit(p.table,"[+0x"+hex_rva(p.object)+"]=+0x"+hex_rva(p.table));
                if (value.kind==Input && p.positive) cast_targets(p.positive,0);
                if (value.kind==Cast || value.kind==MsCast) cast_targets(value.address,value.source,value.kind==MsCast);
                if (value.kind==Forward) follow(value.address);
                break;
            }
            if (terminal_instruction(ins,image.pe.subsystem) || cat==ZYDIS_CATEGORY_INTERRUPT) break;
            if (cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR || cat==ZYDIS_CATEGORY_CALL) {
                const auto dest=ins.raw.imm[0].is_relative ? std::int64_t(p.ip)+ins.raw.imm[0].value.s : -1;
                const bool tail=cat==ZYDIS_CATEGORY_UNCOND_BR && (dest<p.begin || dest>=p.end);
                if (cat==ZYDIS_CATEGORY_CALL || tail) {
                    const auto a=p.regs[1],b=p.regs[2],c=p.regs[8],d=p.regs[9];
                    auto callee=dest>=0 && dest<image.pe.image_size ?
                        import_thunk_name(image,static_cast<std::uint32_t>(dest)) : import_target(image,ip,ins,ops[0]);
                    for (auto &ch:callee) {
                        if (ch=='!') break;
                        if (ch>='A' && ch<='Z') ch=char(ch-'A'+'a');
                    }
                    // A runtime type check is no longer current. Retain
                    // observed stores solely as explicit memory conditions.
                    p.positive=0;
                    for (unsigned r:{0u,1u,2u,8u,9u,10u,11u}) p.regs[r]={};
                    if (a.kind==TypeInfo && b.kind==Address && callee.ends_with("!_ZNKSt9type_infoeqERKS_"))
                        p.regs[0]={TypeMatch,b.address};
                    else if (a.kind==Input && b.kind==Address && c.kind==Address &&
                             callee=="libstdc++-6.dll!__dynamic_cast")
                        p.regs[0]={Cast,c.address,b.address};
                    else if (a.kind==Input && c.kind==Address && d.kind==Address &&
                             (callee=="vcruntime140.dll!__RTDynamicCast" || callee=="vcruntime140d.dll!__RTDynamicCast"))
                        p.regs[0]={MsCast,d.address,c.address};
                    else if (a.kind==Input && callee.empty() && dest>0 && dest<image.pe.image_size)
                        p.regs[0]={Forward,static_cast<std::uint32_t>(dest)};
                    if (tail) {
                        const auto value=p.regs[0];
                        if (!initializing && (value.kind==Cast || value.kind==MsCast))
                            cast_targets(value.address,value.source,value.kind==MsCast);
                        if (p.regs[0].kind==Forward) follow(p.regs[0].address);
                        break;
                    }
                } else if (dest<p.begin || dest>=p.end) break;
                else if (cat==ZYDIS_CATEGORY_UNCOND_BR) p.ip=static_cast<std::uint32_t>(dest);
                else {
                    auto taken=p;
                    taken.ip=static_cast<std::uint32_t>(dest);
                    if (p.match && (m==ZYDIS_MNEMONIC_JZ || m==ZYDIS_MNEMONIC_JNZ)) {
                        if ((m==ZYDIS_MNEMONIC_JZ)==p.equal) taken.positive=p.match;
                        else p.positive=p.match;
                    }
                    taken.match=0;
                    if (work.size()<16) work.push_back(taken);
                }
                p.match=0;
                continue;
            }
            if (ins.cpu_flags) { p.match=0; p.equal=false; }
            if (m==ZYDIS_MNEMONIC_TEST && ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[0].reg.value==ZYDIS_REGISTER_AL &&
                ops[1].reg.value==ZYDIS_REGISTER_AL && p.regs[0].kind==TypeMatch) p.match=p.regs[0].address;
            auto reg=[&](ZydisRegister r){return id(r)<16 ? p.regs[id(r)] : Value{};};
            auto read=[&](const ZydisDecodedOperand &src) {
                if (src.type==ZYDIS_OPERAND_TYPE_REGISTER) return reg(src.reg.value);
                if (indexed_pointer(ins,src) && src.mem.index==ZYDIS_REGISTER_NONE) {
                    const auto base=reg(src.mem.base);
                    if (base.kind==Input && !src.mem.disp.value) return Value{Vptr};
                    if (base.kind==Vptr && src.mem.disp.value==-8) return Value{TypeInfo};
                }
                return Value{};
            };
            if (m==ZYDIS_MNEMONIC_CMP && ops[0].size==64) {
                auto a=read(ops[0]),b=read(ops[1]);
                if (a.kind==Address) std::swap(a,b);
                if (a.kind==TypeInfo && b.kind==Address) { p.match=b.address; p.equal=true; }
            }
            Value value{};
            if ((m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_LEA) && ops[0].size==64) {
                const auto &src=ops[1];
                if (m==ZYDIS_MNEMONIC_MOV) value=read(src);
                else if (ins.address_width==64) {
                    if (const auto addr=static_address(image,ip,ins,src)) value={Address,*addr};
                    else if (src.mem.index==ZYDIS_REGISTER_NONE && !src.mem.disp.value) value=reg(src.mem.base);
                }
            }
            // Commit constructor evidence only at normal return. A base
            // vptr is often overwritten, even in a tiny derived constructor.
            for (unsigned i=0;i<ins.operand_count;++i) {
                const auto &dst=ops[i];
                if (dst.type!=ZYDIS_OPERAND_TYPE_MEMORY || !(dst.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                const bool full=i==0 && m==ZYDIS_MNEMONIC_MOV && dst.size==64 && value.kind==Address;
                if (auto addr=static_address(image,ip,ins,dst)) {
                    if (full) { p.object=*addr; p.table=value.address; }
                    else if (*addr<p.object+UINT64_C(8) && std::uint64_t(*addr)+dst.size/8>p.object) p.table=0;
                } else if (ins.address_width==64 && dst.mem.index==ZYDIS_REGISTER_NONE &&
                           dst.mem.segment!=ZYDIS_REGISTER_GS && dst.mem.segment!=ZYDIS_REGISTER_FS &&
                           reg(dst.mem.base).kind==Input) {
                    if (dst.mem.disp.value<8 && dst.mem.disp.value> -std::int64_t(dst.size/8)) {
                        p.input_table=full && !dst.mem.disp.value ? value.address : 0;
                        p.positive=p.match=0;
                    }
                } else if (full && indexed_pointer(ins,dst) && dst.mem.index==ZYDIS_REGISTER_NONE &&
                           !dst.mem.disp.value && reg(dst.mem.base).kind==Address) {
                    p.object=reg(dst.mem.base).address;
                    p.table=value.address;
                } else if (dst.mem.base!=ZYDIS_REGISTER_RSP) p.table=p.input_table=p.positive=p.match=0;
            }
            for (unsigned i=0;i<ins.operand_count;++i) {
                const auto &op=ops[i];
                if (op.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(op.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                const auto index=id(op.reg.value);
                if (index<16) p.regs[index]=i ? Value{} : value;
            }
        }
    }
    return result;
}

// Recover [[ [argument + member] ] + slot]. The argument and both
// offsets must agree at every predecessor, including direct branches.
// A stack spill transports a value and never adds a level of indirection.
struct FieldSource {
    std::uint32_t argument,member,slot;
    bool operator==(const FieldSource &) const = default;
};
std::optional<FieldSource> field_source(const Image &image,FunctionRegions::Span fn,
        std::uint32_t site,const TransferPaths &paths,bool &abi) {
    struct State {
        std::uint32_t ip,member=0,slot=0,spill=UINT32_MAX;
        unsigned loads=0;
        ZydisRegister reg=ZYDIS_REGISTER_NONE;
        bool operator==(const State &) const = default;
    };
    auto read=[](State &s,const ZydisDecodedInstruction &ins,const ZydisDecodedOperand &op) {
        if (op.type==ZYDIS_OPERAND_TYPE_REGISTER && ZydisRegisterGetClass(op.reg.value)==ZYDIS_REGCLASS_GPR64) {
            s.reg=op.reg.value;
            return s.reg!=ZYDIS_REGISTER_RSP;
        }
        if (!indexed_pointer(ins,op) || op.mem.index!=ZYDIS_REGISTER_NONE) return false;
        const auto off=op.mem.disp.value;
        if (off<0 || off>(1<<20) || (off&7)) return false;
        s.reg=op.mem.base;
        if (s.reg==ZYDIS_REGISTER_RSP) {
            s.spill=static_cast<std::uint32_t>(off);
            return true;
        }
        switch (s.loads++) {
        case 0: s.slot=static_cast<std::uint32_t>(off); return off<32768;
        case 1: return off==0;
        case 2: s.member=static_cast<std::uint32_t>(off); return true;
        default: return false;
        }
    };
    State start{site};
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
    if (!intel_decoder().read_data(image.at(site,true),ins,args) || ins.operand_count_visible!=1 ||
        (ins.mnemonic!=ZYDIS_MNEMONIC_JMP && ins.mnemonic!=ZYDIS_MNEMONIC_CALL) ||
        !read(start,ins,args[0])) return {};
    std::optional<FieldSource> result;
    std::vector<State> work{start};
    unsigned fuel=384;
    for (std::size_t i=0;i<work.size();++i) {
        const auto state=work[i];
        if (paths.root(state.ip)) {
            if (state.ip!=fn.first || state.loads!=3 || state.spill!=UINT32_MAX) return {};
            constexpr ZydisRegister parameters[]{ZYDIS_REGISTER_RCX,ZYDIS_REGISTER_RDX,ZYDIS_REGISTER_R8,ZYDIS_REGISTER_R9};
            unsigned index=0;
            while (index<4 && parameters[index]!=state.reg) ++index;
            const FieldSource source{index,state.member,state.slot};
            if (index==4 || (result && *result!=source)) return {};
            result=source;
            continue;
        }
        auto step=[&](std::uint32_t pc) {
            if (!fuel || pc<fn.first || pc>=fn.second) return false;
            --fuel;
            auto s=state;
            s.ip=pc;
            if (!intel_decoder().read_data(image.at(pc,true),ins,args) || ins.length>fn.second-pc) return false;
            const auto kind=ins.meta.category;
            if (kind==ZYDIS_CATEGORY_INTERRUPT || kind==ZYDIS_CATEGORY_SYSCALL || kind==ZYDIS_CATEGORY_SYSTEM ||
                kind==ZYDIS_CATEGORY_SYSRET || terminal_instruction(ins,image.pe.subsystem)) return false;
            if (kind==ZYDIS_CATEGORY_CALL) {
                // Shadow space is reserved for the called function.
                if (s.spill!=UINT32_MAX ? s.spill<32 : !win64_nonvolatile_gpr(s.reg)) return false;
                abi=true;
            } else {
                for (unsigned j=0;j<ins.operand_count;++j) {
                    const auto &op=args[j];
                    if (!(op.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                    if (op.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                        if (ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,op.reg.value)!=state.reg)
                            continue;
                        if (state.spill!=UINT32_MAX || j || ins.mnemonic!=ZYDIS_MNEMONIC_MOV ||
                            ins.operand_count_visible!=2 || op.size!=64 || !read(s,ins,args[1])) return false;
                    } else if (state.spill!=UINT32_MAX && op.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                        if (op.mem.base!=ZYDIS_REGISTER_RSP || op.mem.index!=ZYDIS_REGISTER_NONE ||
                            ins.address_width!=64 || !op.size) return false;
                        const auto off=op.mem.disp.value;
                        if (off>=state.spill+8 || off+op.size/8<=state.spill) continue;
                        if (j || ins.mnemonic!=ZYDIS_MNEMONIC_MOV || off!=state.spill || op.size!=64 ||
                            op.mem.segment!=ZYDIS_REGISTER_SS || args[1].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                            !read(s,ins,args[1])) return false;
                        s.spill=UINT32_MAX;
                    }
                }
            }
            if (std::find(work.begin(),work.end(),s)==work.end()) work.push_back(s);
            return true;
        };
        const auto len=paths.previous(state.ip);
        if (len && !step(state.ip-len)) return {};
        bool incoming=false,valid=true;
        if (!paths.predecessors(state.ip,[&](auto pc) {
            incoming=true;
            if (valid) valid=step(pc);
        }) || !valid || (!len && !incoming)) return {};
    }
    return result;
}

// libstdc++ can compare the strong and weak counts as one word. On the
// equal arm it zeroes both, calls _M_dispose, then reloads the vptr for
// _M_destroy. Recognize the whole protocol on a single receiver. Offsets
// alone, or a pair of neighboring virtual calls, are insufficient.
bool last_owner(const Image &image,FunctionRegions::Span fn,std::uint32_t site,const TransferPaths &paths) {
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
    auto pc=site;
    auto read=[&] {
        return pc>=fn.first && pc<fn.second && intel_decoder().read(image.at(pc,true),ins,v) &&
               ins.length<=fn.second-pc;
    };
    if (!read() || ins.mnemonic!=ZYDIS_MNEMONIC_JMP || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
        ins.operand_count_visible!=1) return false;
    auto back=[&](bool edge=false) {
        const auto len=paths.previous(pc);
        unsigned count=bool(len);
        auto prior=pc-len;
        if (paths.root(pc) || !paths.predecessors(pc,[&](auto p){prior=p;++count;}) ||
            count!=1 || (!len && !edge)) return false;
        const auto next=pc;
        pc=prior;
        if (!read()) return false;
        if (len) return len==ins.length;
        return ins.mnemonic==ZYDIS_MNEMONIC_JZ && ins.raw.imm[0].is_relative &&
               std::int64_t(pc)+ins.length+ins.raw.imm[0].value.s==next;
    };
    const auto reg=[](const ZydisDecodedOperand &op) {
        return op.type==ZYDIS_OPERAND_TYPE_REGISTER && ZydisRegisterGetClass(op.reg.value)==ZYDIS_REGCLASS_GPR64 ?
            op.reg.value : ZYDIS_REGISTER_NONE;
    };
    auto mem=[&](const auto &op) {
        return indexed_pointer(ins,op) && op.mem.index==ZYDIS_REGISTER_NONE;
    };
    // Find the unique equality edge into the fast path, whether taken
    // or fallthrough. No other known entry may bypass a receiver write.
    unsigned steps=0;
    std::uint32_t begin;
    do {
        begin=pc;
        const bool fallthrough=paths.previous(pc)!=0;
        if (++steps>18 || !back(true)) return false;
        if (ins.meta.category==ZYDIS_CATEGORY_COND_BR) {
            if (ins.mnemonic!=(fallthrough ? ZYDIS_MNEMONIC_JNZ : ZYDIS_MNEMONIC_JZ)) return false;
            break;
        }
    } while (true);
    if (!back() || ins.mnemonic!=ZYDIS_MNEMONIC_CMP) return false;
    const auto a=reg(v[0]),b=reg(v[1]);
    if (!a || !b || a==b || a==ZYDIS_REGISTER_RSP || b==ZYDIS_REGISTER_RSP ||
        !back() || ins.mnemonic!=ZYDIS_MNEMONIC_MOV ||
        (reg(v[0])!=a && reg(v[0])!=b) || v[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
        v[1].imm.value.u!=UINT64_C(0x100000001)) return false;
    const auto counts=reg(v[0])==a ? b : a;
    if (!back()) return false;
    ZydisRegister address=ZYDIS_REGISTER_NONE;
    if (ins.mnemonic==ZYDIS_MNEMONIC_LEA) {
        address=reg(v[0]);
        if (!address || address==counts || address==ZYDIS_REGISTER_RSP || !back()) return false;
    }
    if (ins.mnemonic!=ZYDIS_MNEMONIC_MOV || reg(v[0])!=counts || !mem(v[1]) || v[1].mem.disp.value!=8)
        return false;
    const auto object=v[1].mem.base;
    if (object==a || object==b || object==address || object==ZYDIS_REGISTER_RSP) return false;

    enum Value { Unknown, Receiver, TablePointer, Destroy, Zero };
    std::array<Value,32> regs{};
    auto value=[&](ZydisRegister r)->Value& {return regs[ZydisRegisterGetId(r)];};
    value(object)=Receiver;
    bool cleared=false,disposed=false;
    std::int64_t spill=-1;
    pc=begin;
    while (pc<=site && read()) {
        const auto m=ins.mnemonic;
        if (!ins.operand_count_visible) return false;
        const auto dst=reg(v[0]);
        if (pc==site) {
            if (!disposed || value(ZYDIS_REGISTER_RCX)!=Receiver) return false;
            return dst ? value(dst)==Destroy :
                mem(v[0]) && value(v[0].mem.base)==TablePointer && v[0].mem.disp.value==24;
        }
        if (m==ZYDIS_MNEMONIC_CALL && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
            !disposed && cleared && value(ZYDIS_REGISTER_RCX)==Receiver &&
            mem(v[0]) && value(v[0].mem.base)==TablePointer && v[0].mem.disp.value==16) {
            disposed=true;
            for (unsigned i=0;i<regs.size();++i)
                if (regs[i]!=Receiver || !win64_nonvolatile_gpr(ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,static_cast<ZyanU8>(i))))
                    regs[i]=Unknown;
        } else if (disposed && m==ZYDIS_MNEMONIC_POP && dst && dst!=ZYDIS_REGISTER_RSP) {
            value(dst)=Unknown;
            spill=-1;
        } else if (disposed && m==ZYDIS_MNEMONIC_ADD && dst==ZYDIS_REGISTER_RSP &&
                   v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            spill=-1;
        } else if (m==ZYDIS_MNEMONIC_XOR && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                   v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[0].reg.value==v[1].reg.value &&
                   (dst || ZydisRegisterGetClass(v[0].reg.value)==ZYDIS_REGCLASS_GPR32)) {
            const auto r=ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,v[0].reg.value);
            if (r==ZYDIS_REGISTER_RSP) return false;
            value(r)=Zero;
        } else if (m==ZYDIS_MNEMONIC_MOV && dst && dst!=ZYDIS_REGISTER_RSP) {
            if (const auto src=reg(v[1])) value(dst)=value(src);
            else if (!mem(v[1])) return false;
            else if (v[1].mem.base==ZYDIS_REGISTER_RSP && spill>=32 && spill==v[1].mem.disp.value)
                value(dst)=Receiver;
            else if (value(v[1].mem.base)==Receiver && !v[1].mem.disp.value) value(dst)=TablePointer;
            else if (disposed && value(v[1].mem.base)==TablePointer && v[1].mem.disp.value==24)
                value(dst)=Destroy;
            else return false;
        } else if (m==ZYDIS_MNEMONIC_MOV && !disposed && mem(v[0])) {
            const auto src=reg(v[1]);
            if (v[0].mem.base==ZYDIS_REGISTER_RSP && v[0].mem.disp.value>=32 && src && value(src)==Receiver)
                spill=v[0].mem.disp.value;
            else if (value(v[0].mem.base)==Receiver && v[0].mem.disp.value==8 &&
                     ((v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !v[1].imm.value.u) ||
                      (src && value(src)==Zero))) cleared=true;
            else return false;
        } else return false;
        pc+=ins.length;
    }
    return false;
}

// A constructor may store an allocation into the owner's field either
// before or after installing its vptr. Observe both stores on the same
// fallthrough path. The value is evidence for a conditional example only:
// another constructor or an intervening assignment can change the field.
std::uint32_t installed_control(const Image &image,std::uint32_t entry,std::uint32_t field) {
    const auto range=image.function_range(entry);
    if (!range || range->first!=entry) return 0;
    enum Kind { Unknown, Self, Allocation, Address };
    struct Value { Kind kind; std::uint32_t addr; };
    std::array<Value,32> gp{},low{};
    gp[1]={Self};
    auto reg=[&](ZydisRegister r)->Value {
        if (ZydisRegisterGetClass(r)==ZYDIS_REGCLASS_GPR64) return gp[ZydisRegisterGetId(r)];
        if (ZydisRegisterGetClass(r)==ZYDIS_REGCLASS_XMM) return low[ZydisRegisterGetId(r)];
        return {};
    };
    bool stored=false;
    std::uint32_t table=0,ip=entry;
    for (unsigned fuel=64;fuel && ip<range->second;--fuel) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
        if (!intel_decoder().read_data(image.at(ip,true),ins,v) || ins.length>range->second-ip) break;
        const auto pc=ip;
        ip+=ins.length;
        const auto m=ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_CALL) {
            // Retain only nonvolatile aliases of this. An allocation result
            // is never merged with any earlier or later return value.
            const auto target=ins.raw.imm[0].is_relative ? std::int64_t(ip)+ins.raw.imm[0].value.s : -1;
            const auto name=target>0 && target<image.pe.image_size ?
                import_thunk_name(image,static_cast<std::uint32_t>(target)) : import_target(image,pc,ins,v[0]);
            for (unsigned i=0;i<gp.size();++i)
                if (gp[i].kind!=Self || !win64_nonvolatile_gpr(ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,static_cast<ZyanU8>(i))))
                    gp[i]={};
            low={};
            if (name.ends_with("!_Znwy") || name.ends_with("!_Znwm")) gp[0]={Allocation};
            stored=false;
            table=0;
            continue;
        }
        if (ins.meta.category==ZYDIS_CATEGORY_RET ||
            (stored && table && ins.meta.category==ZYDIS_CATEGORY_COND_BR)) return stored ? table : 0;
        if (ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR || terminal_instruction(ins,image.pe.subsystem)) break;
        const bool move=m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVQ || m==ZYDIS_MNEMONIC_MOVUPS ||
                        m==ZYDIS_MNEMONIC_MOVAPS || m==ZYDIS_MNEMONIC_MOVDQU || m==ZYDIS_MNEMONIC_MOVDQA;
        Value src{};
        if (ins.operand_count_visible==2 && v[0].size>=64) {
            if (move && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER) src=reg(v[1].reg.value);
            if (m==ZYDIS_MNEMONIC_LEA && v[1].mem.base==ZYDIS_REGISTER_RIP)
                if (const auto rva=static_address(image,pc,ins,v[1])) src={Address,*rva};
        }
        for (unsigned j=0;j<ins.operand_count;++j) {
            const auto &dst=v[j];
            if (dst.type!=ZYDIS_OPERAND_TYPE_MEMORY || !(dst.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            if (dst.mem.base==ZYDIS_REGISTER_RSP && dst.mem.index==ZYDIS_REGISTER_NONE) continue;
            if (j || !move || ins.address_width!=64 || dst.mem.index!=ZYDIS_REGISTER_NONE ||
                dst.mem.segment==ZYDIS_REGISTER_FS || dst.mem.segment==ZYDIS_REGISTER_GS) return 0;
            const auto base=reg(dst.mem.base).kind;
            const auto off=dst.mem.disp.value;
            if (base==Self) {
                if (off<field+8 && off+dst.size/8>field) stored=off==field && src.kind==Allocation;
            } else if (base==Allocation) {
                if (off<8 && off+dst.size/8>0) table=!off && src.kind==Address ? src.addr : 0;
            } else return 0;
        }
        for (unsigned j=0;j<ins.operand_count;++j) {
            const auto &dst=v[j];
            if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(dst.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            const auto parent=ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,dst.reg.value);
            const auto kind=ZydisRegisterGetClass(parent);
            const auto value=j ? Value{} : src;
            if (kind==ZYDIS_REGCLASS_GPR64) gp[ZydisRegisterGetId(parent)]=value;
            else if (kind==ZYDIS_REGCLASS_ZMM || kind==ZYDIS_REGCLASS_YMM || kind==ZYDIS_REGCLASS_XMM)
                low[ZydisRegisterGetId(parent)]=value;
        }
    }
    return 0;
}

std::string release_constructor(const Image &image,FunctionRegions::Span fn,std::uint32_t site,
                                const TransferPaths &paths) {
    if (!image.coff) return {};
    const auto &symbols=image.coff->load(image);
    auto [d1,d2]=symbols.alias_pair(fn.first);
    if (d1.ends_with("D2Ev")) std::swap(d1,d2);
    if (!d1.starts_with("_ZN") || !d1.ends_with("D1Ev") || !d2.ends_with("D2Ev") ||
        d1.substr(0,d1.size()-4)!=d2.substr(0,d2.size()-4)) return {};
    auto path=d1.substr(3,d1.size()-7);
    std::string owner;
    while (!path.empty()) if (!component(path,owner)) return {};
    const auto constructors=symbols.prefix(std::string(d1.substr(0,d1.size()-4))+"C1E");
    if (constructors.empty() || constructors.size()>8) return {};
    bool abi=false;
    const auto field=field_source(image,fn,site,paths,abi);
    if (!field || field->argument || field->slot!=24) return {};
    const auto &rows=image.dispatch_catalog->release;
    std::string result;
    for (const auto &[name,entry]:constructors) {
        if (name.find('.')!=name.npos || symbols.resolve(name)!=entry) continue;
        if (symbols.label(entry)!=name) {
            auto [first,second]=symbols.alias_pair(entry);
            if (second==name) std::swap(first,second);
            auto base=std::string(name);
            base[d1.size()-3]='2';
            if (first!=name || second!=base) continue;
        }
        const auto table=installed_control(image,entry,field->member);
        if (!table) continue;
        const auto it=std::lower_bound(rows.begin(),rows.end(),std::pair{table,std::uint32_t{0}});
        if (it==rows.end() || it->first!=table) continue;
        if (!result.empty()) return {}; // Multiple constructor witnesses.
        result=" ; if ctor +0x"+hex_rva(entry)+" field +0x"+hex_rva(field->member)+
               " retains vptr=+0x"+hex_rva(table)+" => +0x"+hex_rva(it->second);
    }
    return result;
}

// Different control blocks often use one tiny forwarding stub per type.
// Keep the stub as the selectable target. Report the common destination
// only if the entire catalog agrees, or the lone exception is shown too.
std::string shared_release_tail(const Image &image,const Image::DispatchCatalog &catalog) {
    auto tail=[&](std::uint32_t ip) -> std::uint32_t {
        const auto start=ip;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!intel_decoder().read(image.at(ip,true),ins,args)) return 0;
        // Sized delete passes the allocation size as a second argument.
        if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && args[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            args[0].reg.value==ZYDIS_REGISTER_EDX && args[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            ip+=ins.length;
            if (!intel_decoder().read(image.at(ip,true),ins,nullptr)) return 0;
        }
        if (ins.mnemonic!=ZYDIS_MNEMONIC_JMP || !ins.raw.imm[0].is_relative ||
            !image.readonly_section(start,ip-start+ins.length,true) ||
            !image.loader_unchanged(start,ip-start+ins.length)) return 0;
        const auto dest=std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s;
        if (dest<=0 || dest>=image.pe.image_size || (dest>=start && dest<std::int64_t(ip)+ins.length)) return 0;
        const auto target=static_cast<std::uint32_t>(dest);
        return intel_decoder().read(image.at(target,true),ins,nullptr) ? target : 0;
    };
    const auto &rows=catalog.release;
    if (rows.size()<3) return {};
    const auto a=tail(rows[0].second),b=tail(rows[1].second);
    const auto common=a==b ? a : tail(rows[2].second);
    if (!common || (common!=a && common!=b)) return {};
    const auto count=rows.size();
    auto other=count;
    for (std::size_t i=0;i<count;++i) {
        const auto target=i==0 ? a : i==1 ? b : tail(rows[i].second);
        if (target==common) continue;
        if (other!=count) return {};
        other=i;
    }
    const auto label=import_thunk_name(image,common,true);
    auto text=other==count ? std::string(" ; all") : " ; "+std::to_string(count-1)+"/"+std::to_string(count);
    text+=" tail +0x"+hex_rva(common);
    if (!label.empty()) text+=" ("+label+")";
    if (other!=count)
        text+=", vptr +0x"+hex_rva(rows[other].first)+" => +0x"+hex_rva(rows[other].second);
    return text;
}

// Recognize a family of exported type descriptors without relying on
// a library name or an ABI-specific offset. For d = [object+k], require
// [d+k] = meta and [meta+k] = meta. Evaluate [d+b] or [[d+a]+b]
// as specified by the loads. Mutable fields are conditional initializers.
std::string descriptor_targets(const Image &image,FilePointers &slots,const DispatchInput &info,
                               DispatchPreview &preview) {
    std::call_once(image.dispatch_once,[&]{collect(image,slots);});
    if (!image.dispatch_catalog) return {};
    const auto &catalog=*image.dispatch_catalog;
    if (catalog.relocated.empty()) return {};
    const auto &layout=info.descriptor;
    const auto [key,table,method]=layout;
    auto render=[&](const Image::DispatchCatalog::Rows &rows) -> std::string {
        if (rows.empty()) return {};
        preview.mappings={rows,true};
        return " ; "+std::to_string(rows.size())+" exported descriptor mappings [*] if slots unchanged";
    };
    std::lock_guard lock(catalog.debug_mutex);
    const auto cached=catalog.descriptors.find(layout);
    if (cached!=catalog.descriptors.end()) return render(cached->second);
    // Reaching a cache limit must not disable future queries.
    Image::DispatchCatalog::Rows transient_rows;
    auto &rows=catalog.descriptors.size()<64 ? catalog.descriptors[layout] : transient_rows;
    image.export_aliases(0); // Publish the ordered index before reading it.
    const auto &exports=image.names_by_rva;
    auto initial=[&](std::uint32_t base,unsigned field) -> std::optional<std::uint32_t> {
        if (!base || (base&7) || std::uint64_t(base)+field+8>image.pe.image_size) return {};
        const auto slot=base+field;
        const auto [lo,hi]=std::equal_range(catalog.relocated.begin(),catalog.relocated.end(),slot);
        if (hi-lo!=1) return {};
        // Do not step into a different named record, even if its pointer
        // at this offset happens to lead to a plausible implementation.
        auto next=std::upper_bound(exports.begin(),exports.end(),base,[](auto addr,const auto &p){return addr<p.first;});
        if (next!=exports.end() && next->first<slot+8) return {};
        if (auto rva=slots.mapped(slot)) return rva;
        return slots.initial(slot,false);
    };
    Image::DispatchCatalog::Rows transient_bases;
    auto found=catalog.descriptor_bases.find(key);
    if (found==catalog.descriptor_bases.end()) {
        std::uint32_t previous=0;
        for (const auto &[base,name]:exports) {
            if (previous==base) continue;
            previous=base;
            const auto meta=initial(base,key);
            if (!meta || image.export_aliases(*meta).empty() || initial(*meta,key)!=meta) continue;
            transient_bases.emplace_back(base,*meta);
        }
        if (catalog.descriptor_bases.size()<32 && transient_bases.size()<=4096)
            found=catalog.descriptor_bases.emplace(key,std::move(transient_bases)).first;
    }
    const auto &bases=found==catalog.descriptor_bases.end() ? transient_bases : found->second;
    std::map<std::uint32_t,Image::DispatchCatalog::Rows> groups;
    unsigned matches=0;
    for (const auto &[base,meta]:bases) {
        auto dest=initial(base,table ? table : method);
        if (table && dest) dest=initial(*dest,method);
        if (!dest) continue;
        ZydisDecodedInstruction first;
        if (!intel_decoder().read(image.at(*dest,true),first,nullptr)) continue;
        const auto piece=image.runtime_piece(*dest);
        if (piece && piece->entry!=*dest) continue;
        if (++matches>4096) return {};
        groups[meta].emplace_back(base,*dest);
    }
    for (const auto &[meta,group]:groups)
        if (group.size()>1) rows.insert(rows.end(),group.begin(),group.end());
    if (groups.size()>1) std::sort(rows.begin(),rows.end());
    auto result=render(rows);
    if (!transient_rows.empty()) preview.mappings.own(std::move(transient_rows));
    return result;
}

// A stack probe sits between function entry and the first argument store.
// Accept a direct helper only when every local branch lands on an observed
// instruction and no instruction can change the tracked argument.
bool preserves_rdx(const Image &image,std::uint32_t start) {
    std::array<std::uint32_t,32> starts{},targets{};
    unsigned count=0;
    auto pc=start;
    for (unsigned i=0;i<starts.size();++i) {
        starts[i]=pc;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
        if (!intel_decoder().read_data(image.at(pc,true),ins,v) || !image.readonly_section(pc,ins.length,true)) return false;
        for (unsigned j=0;j<ins.operand_count;++j)
            if (v[j].type==ZYDIS_OPERAND_TYPE_REGISTER && (v[j].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
                ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,v[j].reg.value)==ZYDIS_REGISTER_RDX)
                return false;
        pc+=ins.length;
        if (ins.mnemonic==ZYDIS_MNEMONIC_RET) {
            for (unsigned k=0;k<count;++k)
                if (!std::binary_search(starts.begin(),starts.begin()+i+1,targets[k])) return false;
            return true;
        }
        if (ins.meta.category==ZYDIS_CATEGORY_COND_BR) {
            if (!ins.raw.imm[0].is_relative) return false;
            const auto dest=std::int64_t(pc)+ins.raw.imm[0].value.s;
            if (dest<start || dest>=image.pe.image_size) return false;
            targets[count++]=static_cast<std::uint32_t>(dest);
        } else if (ins.mnemonic!=ZYDIS_MNEMONIC_PUSH && ins.mnemonic!=ZYDIS_MNEMONIC_POP &&
                   ins.mnemonic!=ZYDIS_MNEMONIC_LEA && ins.mnemonic!=ZYDIS_MNEMONIC_CMP &&
                   ins.mnemonic!=ZYDIS_MNEMONIC_SUB && ins.mnemonic!=ZYDIS_MNEMONIC_OR &&
                   ins.mnemonic!=ZYDIS_MNEMONIC_TEST && ins.mnemonic!=ZYDIS_MNEMONIC_NOP) return false;
    }
    return false;
}

struct StackPass {
    std::uint32_t callee,site,field,table;
};

// Collect positive witnesses along individual routes. A wrapper initializes
// a stack object and passes its address in RDX. A typed member can then
// store that argument inside a different stack object passed in RCX.
// Never combine a store from one predecessor with a call from another.
void stack_passes(const Image &image,const Image::DispatchCatalog &catalog,std::uint32_t entry,
                  std::vector<StackPass> &passes,unsigned &fuel) {
    const auto range=image.function_range(entry);
    if (!range || range->first!=entry || range->second-entry>4096) return;
    const auto frame=image.fixed_stack_allocation(range->second-1);
    if (!frame || frame->bytes<40 || frame->bytes>(1u<<20)) return;
    enum Kind { Unknown, Argument, Stack, TableAddress, Bounded };
    struct Value { Kind kind; std::uint32_t value; };
    struct Path {
        std::uint32_t ip;
        std::array<Value,16> regs{},low{};
        std::uint32_t argument=0,object=0,table=0;
        int compared=-1;
        std::uint32_t limit=0;
    };
    auto parent=[](ZydisRegister r) {return ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r);};
    auto id=[&](ZydisRegister r) {
        const auto n=ZydisRegisterGetId(parent(r));
        return n>=0 && n<16 ? int(n) : -1;
    };
    std::vector<Path> paths{{entry}};
    paths[0].regs[2]={Argument};
    std::array<bool,4096> seen{};
    for (std::size_t n=0;n<paths.size();++n) {
        auto p=paths[n];
        auto value=[&](ZydisRegister r)->Value {
            const auto k=id(r);
            if (k>=0 && ZydisRegisterGetClass(r)==ZYDIS_REGCLASS_GPR64) return p.regs[k];
            if (k>=0 && ZydisRegisterGetClass(r)==ZYDIS_REGCLASS_XMM) return p.low[k];
            return {};
        };
        while (p.ip<range->second && fuel && !seen[p.ip-entry]) {
            const auto pc=p.ip;
            seen[pc-entry]=true;
            --fuel;
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
            if (!intel_decoder().read_data(image.at(pc,true),ins,v) || ins.length>range->second-pc) break;
            p.ip+=ins.length;
            const auto m=ins.mnemonic;
            const auto cat=ins.meta.category;
            const auto dest=ins.raw.imm[0].is_relative ? std::int64_t(p.ip)+ins.raw.imm[0].value.s : -1;
            if (cat==ZYDIS_CATEGORY_CALL) {
                if (pc<frame->body && dest>0 && dest<image.pe.image_size &&
                    preserves_rdx(image,static_cast<std::uint32_t>(dest))) continue;
                if (dest>0 && dest<image.pe.image_size && passes.size()<256) {
                    const auto target=static_cast<std::uint32_t>(dest);
                    const auto a=p.regs[1],b=p.regs[2];
                    if (a.kind==Stack && p.argument && a.value<=p.argument)
                        passes.push_back({target,pc,p.argument-a.value,0});
                    if (b.kind==Stack && p.table && b.value==p.object)
                        passes.push_back({target,pc,0,p.table});
                }
                for (unsigned i:{0u,1u,2u,8u,9u,10u,11u}) p.regs[i]={};
                p.low={};
                p.table=0;
                p.compared=-1;
                continue;
            }
            if (cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR) {
                if (dest>=frame->body && dest<range->second && paths.size()<48) {
                    auto taken=p;
                    taken.ip=static_cast<std::uint32_t>(dest);
                    taken.compared=-1;
                    paths.push_back(taken);
                }
                if (cat==ZYDIS_CATEGORY_UNCOND_BR) break;
                if (m==ZYDIS_MNEMONIC_JNBE && p.compared>=0)
                    p.regs[p.compared]={Bounded,p.limit};
                p.compared=-1;
                continue;
            }
            p.compared=-1;
            if (terminal_instruction(ins,image.pe.subsystem)) break;
            const bool mov=m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVQ || m==ZYDIS_MNEMONIC_MOVAPS ||
                           m==ZYDIS_MNEMONIC_MOVUPS || m==ZYDIS_MNEMONIC_MOVDQU || m==ZYDIS_MNEMONIC_MOVDQA;
            Value src{};
            if (ins.operand_count_visible==2) {
                if (m==ZYDIS_MNEMONIC_CMP && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && v[0].size==64 &&
                    v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && v[1].imm.value.u<frame->bytes) {
                    p.compared=id(v[0].reg.value);
                    p.limit=static_cast<std::uint32_t>(v[1].imm.value.u);
                }
                if (mov && v[0].size>=64 && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER) src=value(v[1].reg.value);
                if (m==ZYDIS_MNEMONIC_PUNPCKLQDQ) src=value(v[0].reg.value); // low lane retained
                if (m==ZYDIS_MNEMONIC_LEA && ins.address_width==64 && v[0].size==64 &&
                    v[1].mem.index==ZYDIS_REGISTER_NONE) {
                    const auto off=v[1].mem.disp.value;
                    if (v[1].mem.base==ZYDIS_REGISTER_RSP && pc>=frame->body && off>=32 && off<frame->bytes)
                        src={Stack,static_cast<std::uint32_t>(off)};
                    if (v[1].mem.base==ZYDIS_REGISTER_RIP) {
                        if (const auto addr=static_address(image,pc,ins,v[1])) {
                            const auto &tables=catalog.tables;
                            const auto it=std::lower_bound(tables.begin(),tables.end(),*addr,
                                [](const Table &t,auto rva){return t.address<rva;});
                            if (it!=tables.end() && it->address==*addr) src={TableAddress,*addr};
                        }
                    }
                }
            }
            bool stop=false;
            for (unsigned j=0;j<ins.operand_count;++j) {
                const auto &dst=v[j];
                if (!(dst.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                if (dst.type==ZYDIS_OPERAND_TYPE_MEMORY && pc>=frame->body) {
                    const auto base=value(dst.mem.base);
                    if ((dst.mem.base!=ZYDIS_REGISTER_RSP && base.kind!=Stack) ||
                        ins.address_width!=64 || !dst.size || dst.mem.segment==ZYDIS_REGISTER_GS ||
                        dst.mem.segment==ZYDIS_REGISTER_FS) {stop=true;break;}
                    const auto lo=dst.mem.disp.value+(base.kind==Stack ? base.value : 0);
                    auto hi=lo+dst.size/8;
                    if (dst.mem.index!=ZYDIS_REGISTER_NONE) {
                        const auto index=value(dst.mem.index);
                        if (index.kind!=Bounded) {stop=true;break;}
                        hi+=index.value*dst.mem.scale;
                    }
                    if (lo<p.object+8 && hi>p.object) p.table=0;
                    if (lo<p.argument+8 && hi>p.argument) p.argument=0;
                    if (!j && mov && lo>=32 && lo+8<=frame->bytes && dst.mem.index==ZYDIS_REGISTER_NONE) {
                        if (src.kind==Argument) p.argument=static_cast<std::uint32_t>(lo);
                        if (src.kind==TableAddress) {
                            p.object=static_cast<std::uint32_t>(lo);
                            p.table=src.value;
                        }
                    }
                } else if (dst.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                    const auto r=parent(dst.reg.value);
                    const auto k=id(r);
                    if (r==ZYDIS_REGISTER_RSP && pc>=frame->body) {stop=true;break;}
                    if (k<0) continue;
                    const auto kind=ZydisRegisterGetClass(r);
                    if (kind==ZYDIS_REGCLASS_GPR64) p.regs[k]=j ? Value{} : src;
                    else if (kind==ZYDIS_REGCLASS_ZMM || kind==ZYDIS_REGCLASS_YMM || kind==ZYDIS_REGCLASS_XMM)
                        p.low[k]=j ? Value{} : src;
                }
            }
            if (stop) break;
        }
    }
}

void index_bindings(const Image &image,const Image::DispatchCatalog &catalog) {
    const auto dir=image.at(image.xref_dirs.exports.rva);
    if (dir.size()<40 || load_word<std::uint32_t>(dir.data()+20)>4096 ||
        load_word<std::uint32_t>(dir.data()+24)>4096) return;
    struct Export { Method method; std::uint32_t meta=0; std::vector<StackPass> passes; };
    std::map<std::uint32_t,Export> methods;
    std::map<std::pair<bool,std::string>,bool> owners;
    // A qualified symbol alone is insufficient. Require an explicit member
    // qualifier and an unambiguous class type for the first parameter.
    for (auto entry:image.executable_exports()) {
        auto method=signature(image.export_label(entry,512));
        if (!method.member || method.owner.empty()) continue;
        std::uint32_t meta=0;
        if (!method.argument.empty()) {
            const auto it=catalog.names.find({method.microsoft,method.argument});
            if (it!=catalog.names.end()) meta=it->second;
        }
        if (meta) owners[{method.microsoft,method.owner}]=true;
        methods.emplace(entry,Export{std::move(method),meta,{}});
    }
    if (owners.empty()) return;
    unsigned fuel=16384;
    for (auto &[entry,item]:methods) {
        if (!fuel) break;
        if (!owners.contains({item.method.microsoft,item.method.owner}) || image.vectorcall_entry(entry)) continue;
        stack_passes(image,catalog,entry,item.passes,fuel);
    }
    for (const auto &[entry,item]:methods) for (const auto &ctor:item.passes) {
        if (!ctor.table || ctor.callee==entry) continue;
        const auto it=methods.find(ctor.callee);
        if (it==methods.end() || !it->second.meta || item.method.owner!=it->second.method.owner ||
            item.method.microsoft!=it->second.method.microsoft) continue;
        const auto &tables=catalog.tables;
        const auto table=std::lower_bound(tables.begin(),tables.end(),ctor.table,
            [](const Table &t,auto addr){return t.address<addr;});
        if (table==tables.end() || table->address!=ctor.table) continue;
        const auto id=static_cast<std::uint32_t>(table-tables.begin());
        if (!std::binary_search(catalog.views.begin(),catalog.views.end(),std::pair{it->second.meta,id})) continue;
        for (const auto &pass:it->second.passes) {
            if (pass.table || pass.callee==ctor.callee) continue;
            auto &rows=catalog.bindings[{pass.callee,pass.field}];
            const Image::DispatchCatalog::Binding row{ctor.callee,pass.site,id};
            if (rows.size()<64 && std::find(rows.begin(),rows.end(),row)==rows.end()) rows.push_back(row);
        }
    }
}

// Session pages borrow spans. Keep each published row vector in its own
// catalog node and never replace or append to it after publication.
void publish_field(const Image::DispatchCatalog &catalog,std::uint32_t entry,const FieldSource &source,
                   bool abi,DispatchPreview *preview,Image::DispatchCatalog::Rows rows) {
    if (!preview || rows.empty()) return;
    std::sort(rows.begin(),rows.end());
    rows.erase(std::unique(rows.begin(),rows.end()),rows.end());
    const std::array key{entry,source.member,source.slot,source.argument};
    std::lock_guard lock(catalog.debug_mutex);
    if (catalog.field_rows.size()>=512 && !catalog.field_rows.contains(key)) {
        preview->mappings={{},false,abi};
        preview->mappings.own(std::move(rows));
        return;
    }
    const auto it=catalog.field_rows.try_emplace(key,std::move(rows)).first;
    preview->mappings={it->second,false,abi};
}

std::string forwarded_field(const Image &image,FilePointers &slots,std::uint32_t entry,
                            const FieldSource &source,DispatchPreview *preview) {
    if (source.argument || !image.xref_dirs.exports.present || !image.dispatch_catalog) return {};
    const auto &catalog=*image.dispatch_catalog;
    std::call_once(catalog.bindings_once,[&]{index_bindings(image,catalog);});
    const auto found=catalog.bindings.find({entry,source.member});
    if (found==catalog.bindings.end()) return {};
    Candidates alternatives;
    Image::DispatchCatalog::Rows rows;
    const auto &witness=found->second.front();
    for (const auto &e:found->second) {
        // Keep the caller condition exact, even with unrelated users of
        // this helper. Only one caller/call witness is printed per note.
        if (e.caller!=witness.caller || e.call!=witness.call) continue;
        const auto &table=catalog.tables[e.table];
        if (source.slot/8>=table.count) continue;
        const auto target=slots.get(table.address+source.slot);
        if (!target) continue;
        rows.emplace_back(table.address,*target);
        alternatives.add(*target,e.table);
    }
    if (rows.empty()) return {};
    publish_field(catalog,entry,source,true,preview,std::move(rows));
    return alternatives.render(catalog," ; if field +0x"+hex_rva(source.member)+" from +0x"+
        hex_rva(witness.caller)+" (call +0x"+hex_rva(witness.call)+") retains ")+" (Win64 ABI)";
}

// Record the fall-through path of a factory. Each load has a fresh identity.
// Two values at the same displacement in different objects are never equal
// merely because the displacements match. Only actual copies preserve IDs.
struct FactoryTrace {
    struct Value {
        enum Kind : std::uint8_t { Unknown, Pointer, TableAddress, Code } kind=Unknown;
        std::uint32_t id=0,off=0;
    };
    struct Store { std::uint32_t ip,base,off; Value value; };
    struct Guard { std::uint32_t base,off,slot,code; };
    std::vector<Store> stores;
    std::vector<Guard> guards;

    void read(const Image &image,FilePointers &slots,const Image::DispatchCatalog &catalog,
              std::uint32_t entry,std::uint32_t end,unsigned &fuel) {
        std::array<Value,48> regs{};
        for (unsigned i:{1u,2u,8u,9u}) regs[i]={Value::Pointer,i};
        std::vector<Value> loads(10);
        auto shifted=[](Value addr,std::int64_t delta) -> Value {
            if (addr.kind!=Value::Pointer || delta< -std::int64_t(addr.off) || delta>(1<<20)-std::int64_t(addr.off))
                return {};
            addr.off=static_cast<std::uint32_t>(addr.off+delta);
            return addr;
        };
        auto address=[&](const ZydisDecodedOperand &v) -> Value {
            if (v.mem.index!=ZYDIS_REGISTER_NONE || v.mem.segment==ZYDIS_REGISTER_FS ||
                v.mem.segment==ZYDIS_REGISTER_GS) return {};
            const auto i=callback_register(v.mem.base);
            return i<16 ? shifted(regs[i],v.mem.disp.value) : Value{};
        };
        auto literal=[&](std::uint32_t rva) -> Value {
            const auto &tables=catalog.tables;
            const auto pos=std::lower_bound(tables.begin(),tables.end(),rva,
                [](const Table &t,auto addr){return t.address<addr;});
            if (pos!=tables.end() && pos->address==rva && !pos->top)
                return {Value::TableAddress,static_cast<std::uint32_t>(pos-tables.begin())};
            if (image.readonly_section(rva,1,true)) return {Value::Code,rva};
            return {};
        };
        for (auto pc=entry;pc<end && pc-entry<1024 && fuel;) {
            --fuel;
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
            if (!intel_decoder().read_data(image.at(pc,true),ins,v) || ins.length>end-pc) break;
            const auto m=ins.mnemonic;
            const auto cat=ins.meta.category;
            if (terminal_instruction(ins,image.pe.subsystem) || cat==ZYDIS_CATEGORY_CALL ||
                cat==ZYDIS_CATEGORY_UNCOND_BR || cat==ZYDIS_CATEGORY_INTERRUPT || cat==ZYDIS_CATEGORY_SYSCALL ||
                cat==ZYDIS_CATEGORY_SYSRET || cat==ZYDIS_CATEGORY_SYSTEM) break;
            const auto next=pc+ins.length;
            if (resets_callback_lanes(m)) std::fill(regs.begin()+16,regs.end(),Value{});
            auto source=[&](const ZydisDecodedOperand &op) -> Value {
                if (op.size!=64 && op.size!=128) return {};
                if (op.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                    const auto i=callback_register(op.reg.value);
                    return i<regs.size() ? regs[i] : Value{};
                }
                if (op.type!=ZYDIS_OPERAND_TYPE_MEMORY || ins.address_width!=64) return {};
                if (const auto a=static_address(image,pc,ins,op)) {
                    if (m==ZYDIS_MNEMONIC_LEA) return literal(*a);
                    if (!std::binary_search(catalog.relocated.begin(),catalog.relocated.end(),*a)) return {};
                    if (const auto ptr=slots.mapped(*a)) return literal(*ptr);
                    return {};
                }
                const auto addr=address(op);
                if (m==ZYDIS_MNEMONIC_LEA || addr.kind!=Value::Pointer) return addr;
                loads.push_back(addr);
                return {Value::Pointer,static_cast<std::uint32_t>(loads.size()-1)};
            };
            Value val{};
            if (ins.operand_count_visible==2 && (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_LEA))
                val=source(v[1]);
            else if ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) && ins.operand_count_visible==2 &&
                     v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && v[0].size==64 &&
                     v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && v[1].size<=32)
                val=shifted(source(v[0]),m==ZYDIS_MNEMONIC_ADD ? v[1].imm.value.s : -v[1].imm.value.s);
            else if (const auto lane=callback_lane(ins,0);lane && !lane->lane && v[0].size<=128)
                val=source(v[lane->operand]);
            else if (m==ZYDIS_MNEMONIC_CMP && ins.operand_count_visible==2 && v[0].size==64 && next<end) {
                ZydisDecodedInstruction branch;
                if (intel_decoder().read(image.at(next,true),branch,nullptr) && branch.length<=end-next &&
                    (branch.mnemonic==ZYDIS_MNEMONIC_JZ || branch.mnemonic==ZYDIS_MNEMONIC_JNZ)) {
                    auto a=source(v[0]),b=source(v[1]);
                    if (a.kind==Value::Code) std::swap(a,b);
                    if (a.kind==Value::Pointer && !a.off && b.kind==Value::Code) {
                        const auto slot=loads[a.id];
                        const auto object=loads[slot.id];
                        if (object.id && !(slot.off&7) && slot.off<32768)
                            guards.push_back({object.id,object.off,slot.off,b.id});
                    }
                }
            }
            for (unsigned j=0;j<ins.operand_count;++j) {
                const auto &dst=v[j];
                if (!(dst.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                if (dst.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                    const auto i=callback_register(dst.reg.value);
                    if (i<regs.size()) regs[i]=!j && dst.size>=64 ? val : Value{};
                } else if (dst.type==ZYDIS_OPERAND_TYPE_MEMORY && ins.address_width==64) {
                    const auto a=address(dst);
                    if (a.kind!=Value::Pointer) {
                        const auto base=callback_register(dst.mem.base);
                        if (base<16 && regs[base].kind==Value::Pointer)
                            std::erase_if(stores,[&](const Store &s){return s.base==regs[base].id;});
                        continue;
                    }
                    std::erase_if(stores,[&](const Store &s) {
                        return s.base==a.id && a.off<s.off+8 && s.off<a.off+(dst.size+7u)/8;
                    });
                    if (!j && dst.size>=64 && !(a.off&7) &&
                        (val.kind==Value::TableAddress || (val.kind==Value::Pointer && val.off && !(val.off&7))))
                        stores.push_back({pc,a.id,a.off,val});
                }
            }
            pc=next;
        }
    }
};

// Join two independent observations. A complete object receives its own
// vptr and a second primary vptr at +N. A factory stores &owner->member
// at +N into a field of a newly typed object. An untyped owner also
// requires a comparison against a method in that exact embedded table.
void index_installs(const Image &image,FilePointers &slots,const Image::DispatchCatalog &catalog) {
    using V=FactoryTrace::Value;
    struct Member { std::uint32_t owner,table; };
    struct Link { std::uint32_t object,field,store,offset,owner,slot,code; };
    std::map<std::uint32_t,std::vector<Member>> members;
    std::vector<Link> links;
    unsigned fuel=32768,probes=0;
    for (const auto entry:image.executable_exports()) {
        if (!fuel || ++probes>4096 || links.size()>=1024) break;
        const auto span=image.function_range(entry);
        if (!span || span->first!=entry || image.vectorcall_entry(entry)) continue;
        FactoryTrace trace;
        trace.read(image,slots,catalog,entry,span->second,fuel);
        if (trace.stores.size()<2) continue;
        for (const auto &root:trace.stores) {
            if (root.off || root.value.kind!=V::TableAddress) continue;
            for (const auto &s:trace.stores) {
                if (s.base!=root.base || !s.off) continue;
                if (root.base==1 && s.value.kind==V::TableAddress) {
                    members[s.off].push_back({catalog.tables[root.value.id].meta,s.value.id});
                    continue;
                }
                if (s.value.kind!=V::Pointer || s.value.id==root.base) continue;
                const auto value=s.value;
                if (value.id==1) {
                    const auto method=signature(image.export_label(entry,512));
                    if (method.owner.empty() || method.free) continue;
                    const auto meta=catalog.names.find({method.microsoft,method.owner});
                    if (meta!=catalog.names.end() && meta->second)
                        links.push_back({root.value.id,s.off,s.ip,value.off,meta->second,0,0});
                } else {
                    for (const auto &g:trace.guards) if (g.base==value.id && g.off==value.off)
                        links.push_back({root.value.id,s.off,s.ip,value.off,0,g.slot,g.code});
                }
            }
        }
    }
    unsigned checks=32768;
    for (const auto &link:links) {
        const auto at=members.find(link.offset);
        if (at==members.end()) continue;
        for (const auto &m:at->second) {
            if (!checks || catalog.installs.size()>=2048) return;
            --checks;
            const auto &t=catalog.tables[m.table];
            if (link.owner ? link.owner!=m.owner :
                (link.slot/8>=t.count || slots.get(t.address+link.slot)!=link.code)) continue;
            catalog.installs.push_back({link.object,link.field,m.table,link.store});
        }
    }
}

std::string installed_field(const Image &image,FilePointers &slots,FunctionRegions::Span fn,
                            const FieldSource &source,bool abi,DispatchPreview *preview,
                            const DispatchMappings::Rows *declared=nullptr,View named={}) {
    if (!image.xref_dirs.exports.present || !source.member || source.argument>1 ||
        image.vectorcall_entry(fn.first)) return {};
    const auto method=signature(image.export_label(fn.first,512));
    if (source.argument && !method.member) return {};
    const auto &type=source.argument || !method.member ? method.argument : method.owner;
    if (type.empty()) return {};
    const auto &catalog=*image.dispatch_catalog;
    const auto found=catalog.names.find({method.microsoft,type});
    if (found==catalog.names.end() || !found->second) return {};
    // An unqualified Itanium method may be static. Accept RCX as its
    // explicit argument only if this very routine checks a slot of the
    // claimed object against the matching implementation.
    const bool ambiguous=!source.argument && !method.free && !method.member;
    FactoryTrace trace;
    if (ambiguous) {
        unsigned fuel=64;
        trace.read(image,slots,catalog,fn.first,fn.second,fuel);
        if (trace.guards.empty()) return {};
    }
    std::call_once(catalog.installs_once,[&]{index_installs(image,slots,catalog);});
    Candidates alternatives;
    DispatchMappings::Rows rows,stores;
    std::uint32_t first=0;
    bool multiple=false;
    for (const auto &s:catalog.installs) {
        if (s.field!=source.member || !std::binary_search(catalog.views.begin(),catalog.views.end(),
            std::pair{found->second,s.object})) continue;
        const auto &obj=catalog.tables[s.object],&t=catalog.tables[s.table];
        if (ambiguous && std::none_of(trace.guards.begin(),trace.guards.end(),[&](const auto &g) {
            return g.base==1 && !g.off && g.slot/8<obj.count && slots.get(obj.address+g.slot)==g.code;
        })) continue;
        if (source.slot/8>=t.count) continue;
        const auto target=slots.get(t.address+source.slot);
        if (!target) continue;
        if (declared && std::find(declared->begin(),declared->end(),std::pair{t.address,*target})==declared->end()) continue;
        if (!first) first=s.store;
        else if (first!=s.store) multiple=true;
        rows.emplace_back(t.address,*target);
        stores.emplace_back(t.address,s.store);
        alternatives.add(*target,s.table);
    }
    if (rows.empty()) return {};
    if (declared) rows=*declared;
    auto unique=[](auto &v) {
        std::sort(v.begin(),v.end());
        v.erase(std::unique(v.begin(),v.end()),v.end());
    };
    unique(rows);
    const auto total=rows.size();
    if (preview) {
        unique(stores);
        preview->mappings.abi=abi;
        preview->mappings.own(std::move(rows),std::move(stores));
    }
    auto prefix=" ; if "+(named.empty() ? type+" field +0x"+hex_rva(source.member) : std::string(named));
    if (!multiple) prefix+=" from +0x"+hex_rva(first);
    auto note=alternatives.render(catalog,prefix+" retains ");
    if (declared || alternatives.limited) note+=" ; "+std::to_string(total)+" vptrs [*]";
    if (abi) note+=" (Win64 ABI)";
    return note;
}

std::string field_targets(const Image &image,FilePointers &slots,FunctionRegions::Span fn,
                          const DispatchInput &info,std::span<const FlowInstruction> ops,const TransferPaths &paths,
                          DispatchPreview *preview) {
    // Only PE DWARF images have the requisite long COFF section names.
    // Do not initialize debug metadata for ordinary register dispatches.
    if (!info.site || image.symbols || !image.xref_dirs.relocations.present || ops.size()>512) return {};
    if (info.nested && !info.excluded && last_owner(image,fn,info.site,paths)) {
        std::call_once(image.dispatch_once,[&]{ collect(image,slots); });
        if (image.dispatch_catalog && !image.dispatch_catalog->release.empty()) {
            const auto &rows=image.dispatch_catalog->release;
            if (preview) preview->mappings={rows,false};
            std::string note=" ; if libstdc++ _Sp_counted_base, _M_destroy (Win64 ABI)";
            if (rows.size()>4) {
                const auto &catalog=*image.dispatch_catalog;
                std::call_once(catalog.release_once,[&]{catalog.release_tail=shared_release_tail(image,catalog);});
                return note+release_constructor(image,fn,info.site,paths)+
                    " ; "+std::to_string(rows.size())+" RTTI vptr mappings [*]"+catalog.release_tail;
            }
            for (auto [vptr,target]:rows)
                note+=" ; if vptr=+0x"+hex_rva(vptr)+" => +0x"+hex_rva(target);
            return note;
        }
    }
    const bool debug=std::any_of(image.pe.sections.begin(),image.pe.sections.end(),
                                 [](const auto &s){return s.name.starts_with('/');});
    if (!debug && (!image.xref_dirs.exports.present || info.compared || info.excluded)) return {};
    bool abi=false;
    const auto source=field_source(image,fn,info.site,paths,abi);
    if (!source) return {};
    std::call_once(image.dispatch_once,[&]{ collect(image,slots); });
    if (!image.dispatch_catalog || image.dispatch_catalog->names.empty()) return {};
    const auto &catalog=*image.dispatch_catalog;
    auto from_stores=[&] {
        auto result=forwarded_field(image,slots,fn.first,*source,preview);
        if (!result.empty()) return result;
        return installed_field(image,slots,fn,*source,abi,preview);
    };
    if (!debug) return from_stores();
    std::optional<DebugTypes::Function> declaration;
    {
        std::lock_guard lock(catalog.debug_mutex);
        if (!catalog.debug) catalog.debug=std::make_unique<DebugTypes>(image);
        declaration=catalog.debug->lookup(image,fn.first);
        if (declaration) index_records(catalog);
    }
    if (!declaration && !info.compared && !info.excluded) return from_stores();
    if (!declaration || declaration->hidden_result || source->argument>=declaration->parameters.size() ||
        image.vectorcall_entry(fn.first)) return {};
    const auto &arg=declaration->parameters[source->argument];
    auto record=[](View spelling)->View {
        if (!spelling.ends_with('*') && !spelling.ends_with('&')) return {};
        spelling.remove_suffix(1);
        return spelling.find_first_of("*&")==spelling.npos ? spelling : View{};
    };
    const auto owner=record(arg.type);
    if (owner.empty()) return {};
    const DebugTypes::Member *field=nullptr;
    for (const auto &m:declaration->members) {
        if (m.record!=owner || m.offset!=source->member) continue;
        if (field || m.array_count || m.union_id || m.record_bytes<8 || m.record_bytes-8<m.offset) return {};
        field=&m;
    }
    if (!field) return {};
    const auto name=record(field->field.type);
    const auto type=catalog.members.find(name);
    if (name.empty() || type==catalog.members.end() || !type->second) return {};
    const auto &views=catalog.views;
    auto pos=std::lower_bound(views.begin(),views.end(),std::pair{type->second,std::uint32_t{0}});
    Candidates alternatives;
    Image::DispatchCatalog::Rows rows;
    unsigned limit=64;
    for (;pos!=views.end() && pos->first==type->second && limit;++pos,--limit) {
        const auto &t=catalog.tables[pos->second];
        if (source->slot/8>=t.count) continue;
        const auto target=slots.get(t.address+source->slot);
        if (!target || *target==info.excluded) continue;
        alternatives.add(*target,pos->second);
        if (preview && !info.excluded) rows.emplace_back(t.address,*target);
    }
    if (!rows.empty() && !info.compared && !info.excluded && image.xref_dirs.exports.present) {
        const auto label=arg.name+(arg.type.ends_with('&') ? "." : "->")+field->field.name;
        auto result=installed_field(image,slots,fn,*source,abi,preview,&rows,label);
        if (!result.empty()) return result;
    }
    publish_field(catalog,fn.first,*source,abi,preview,std::move(rows));
    alternatives.limited|=pos!=views.end() && pos->first==type->second;
    auto result=alternatives.render(catalog," ; if "+arg.name+(arg.type.ends_with('&') ? "." : "->")+
                                     field->field.name+" ("+field->field.type+") is ");
    if (abi && !result.empty()) result+=" (Win64 ABI)";
    return result;
}

std::optional<std::uint32_t> relocated_initial(const Image &image,FilePointers &slots,std::uint32_t slot) {
    const auto value=slots.initial(slot);
    if (!value) return {};
    unsigned matches=0;
    if (!relocations(image,slot,[&](auto ip){matches+=ip==slot;}) || matches!=1) return {};
    return value;
}

bool wrapper_prologue(ZydisMnemonic m) {
    return m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_ENDBR64 || m==ZYDIS_MNEMONIC_PUSH ||
           m==ZYDIS_MNEMONIC_TEST || m==ZYDIS_MNEMONIC_CMP;
}

bool wrapper_transfer(const ZydisDecodedInstruction &ins) {
    return ins.operand_count_visible==1 &&
           (ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR ||
            (ins.mnemonic==ZYDIS_MNEMONIC_JMP && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_SHORT &&
             ins.raw.imm[0].is_relative));
}

bool wrapper_assignment(ZydisMnemonic m) {
    return m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_LEA || m==ZYDIS_MNEMONIC_XOR ||
           m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB;
}

// Walk backwards through a short wrapper's prologue and the actual caller.
// The field is selected by an instruction in the wrapper, never by assuming
// that adjacent relocated pointers form a table or share a receiver type.
std::optional<std::uint32_t> callback_object(const Image &image,const TransferPaths &paths,
        std::uint32_t site,std::span<const std::uint32_t> prefix,ZydisRegister reg) {
    if (reg==ZYDIS_REGISTER_RSP || ZydisRegisterGetClass(reg)!=ZYDIS_REGCLASS_GPR64) return {};
    for (unsigned steps=0;steps<24;++steps) {
        std::uint32_t pc;
        unsigned len=0;
        if (!prefix.empty()) {
            pc=prefix.back();
            prefix=prefix.first(prefix.size()-1);
        } else {
            bool edge=false;
            len=paths.previous(site);
            if (!len || len>site || paths.root(site) ||
                !paths.predecessors(site,[&](auto){edge=true;}) || edge) return {};
            site-=len;
            pc=site;
        }
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
        if (!intel_decoder().read_data(image.at(pc,true),ins,v) || (len && ins.length!=len)) return {};
        const auto m=ins.mnemonic;
        if (wrapper_prologue(m)) continue;
        if (!wrapper_assignment(m) || ins.operand_count_visible!=2 ||
            v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return {};
        if (ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,v[0].reg.value)!=reg) continue;
        if (v[0].size!=64) return {};
        if (m==ZYDIS_MNEMONIC_LEA && v[1].mem.base==ZYDIS_REGISTER_RIP)
            return static_address(image,pc,ins,v[1]);
        if (m!=ZYDIS_MNEMONIC_MOV || v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            ZydisRegisterGetClass(v[1].reg.value)!=ZYDIS_REGCLASS_GPR64 || v[1].reg.value==ZYDIS_REGISTER_RSP)
            return {};
        reg=v[1].reg.value;
    }
    return {};
}

// A dispatcher can have a short exit behind an argument test. The
// predicate is evaluated at its original PC, independent of how the
// caller produced the register. Only follow one split in the initial
// wrapper. A second guard or an intervening indirect call stops the arm.
std::string initial_branch(const Image &image,const Image::RuntimePiece &piece,
        std::uint32_t test,std::uint32_t ip,const ZydisDecodedInstruction &branch) {
    const auto &rel=branch.raw.imm[0];
    const auto next=ip+branch.length;
    if (!rel.is_relative || rel.value.s<=0 || rel.value.s>=std::int64_t(piece.end-next)) return {};
    const auto taken=next+static_cast<std::uint32_t>(rel.value.s);
    ZydisDecodedInstruction cmp;
    ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    if (!intel_decoder().read(image.at(test,true),cmp,v) || test+cmp.length!=ip ||
        (cmp.mnemonic!=ZYDIS_MNEMONIC_CMP && cmp.mnemonic!=ZYDIS_MNEMONIC_TEST) ||
        cmp.operand_count_visible!=2 || v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        !v[0].size || v[0].size>64) return {};
    std::string rhs;
    std::optional<std::uint64_t> imm;
    if (v[1].type==ZYDIS_OPERAND_TYPE_REGISTER) rhs=ZydisRegisterGetString(v[1].reg.value);
    else if (v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
        imm=v[1].imm.value.u;
        if (v[0].size<64) *imm&=(UINT64_C(1)<<v[0].size)-1;
        rhs=*imm<10 ? std::to_string(*imm) : "0x"+hex_rva(*imm);
    } else return {};
    const auto condition=comparison_condition(cmp.mnemonic,branch.mnemonic,v[0].size,
                                              ZydisRegisterGetString(v[0].reg.value),rhs,imm);
    if (!condition) return {};
    bool overlap=false;
    auto arm=[&](std::uint32_t pc) -> std::string {
        for (unsigned i=0;i<8 && pc<piece.end;++i) {
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
            if (!intel_decoder().read(image.at(pc,true),ins,ops) || ins.length>piece.end-pc ||
                !image.readonly_section(pc,ins.length,true)) return {};
            const auto end=pc+ins.length;
            if (pc<taken && end>taken) {overlap=true;return {};}
            const auto m=ins.mnemonic;
            if (m==ZYDIS_MNEMONIC_CALL || m==ZYDIS_MNEMONIC_JMP) {
                if (!wrapper_transfer(ins)) return {};
                std::string dest;
                if (ins.raw.imm[0].is_relative) {
                    const auto addr=std::int64_t(end)+ins.raw.imm[0].value.s;
                    if (addr<=0 || addr>=image.pe.image_size || (addr>=piece.begin && addr<piece.end)) return {};
                    const auto target=static_cast<std::uint32_t>(addr);
                    if (!image.readonly_section(target,1,true)) return {};
                    const auto callee=image.runtime_piece(target);
                    auto label=import_thunk_name(image,target);
                    if (label.empty()) label=image.export_label(target);
                    if (label.empty() && (!callee || callee->entry!=target || callee->begin!=target)) return {};
                    dest="+0x"+hex_rva(target);
                    if (!label.empty()) dest+=" ("+label+")";
                } else {
                    dest=import_target(image,pc,ins,ops[0]);
                    if (dest.empty()) return {};
                }
                return std::string(m==ZYDIS_MNEMONIC_CALL ? "call" : "jmp")+" @+0x"+hex_rva(pc)+" => "+dest;
            }
            const bool pop=m==ZYDIS_MNEMONIC_POP && ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                           win64_nonvolatile_gpr(ops[0].reg.value);
            if (!pop && !wrapper_prologue(m) && (!wrapper_assignment(m) ||
                ins.operand_count_visible!=2 || ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER)) return {};
            pc=end;
        }
        return {};
    };
    const auto fall=arm(next);
    if (overlap) return {};
    const auto yes=arm(taken);
    if (yes.empty() && fall.empty()) return {};
    const auto prefix=" ; if unchanged, ";
    if (yes==fall) return prefix+yes;
    const auto at=" @+0x"+hex_rva(test);
    if (yes.empty()) return prefix+std::string("!(")+*condition+")"+at+", "+fall;
    auto text=prefix+*condition+at+", "+yes;
    if (!fall.empty()) text+=" ; else "+fall;
    return text;
}

// Evaluate one further transfer only when the callback slot retains its
// initializer. Neither this transfer nor its caller gains a proven edge.
std::string initial_transfer(const Image &image,FilePointers &slots,const TransferPaths &paths,
                             const DispatchInput &info,std::uint32_t start) {
    const auto piece=image.runtime_piece(start);
    if (piece && piece->begin!=start) return {};
    std::array<std::uint32_t,12> prefix;
    auto ip=start;
    for (unsigned n=0;n<prefix.size();++n) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
        if (!intel_decoder().read(image.at(ip,true),ins,v) ||
            (piece && (ip>=piece->end || ins.length>piece->end-ip)) ||
            !image.readonly_section(ip,ins.length,true)) return {};
        const auto m=ins.mnemonic;
        if (piece && n && ins.meta.category==ZYDIS_CATEGORY_COND_BR)
            return initial_branch(image,*piece,prefix[n-1],ip,ins);
        if (m!=ZYDIS_MNEMONIC_CALL && m!=ZYDIS_MNEMONIC_JMP) {
            if (!piece && (n || m!=ZYDIS_MNEMONIC_ENDBR64)) return {};
            if (!wrapper_prologue(m) && (!wrapper_assignment(m) || ins.operand_count_visible!=2 ||
                v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER)) return {};
            prefix[n]=ip;
            ip+=ins.length;
            continue;
        }
        if (!wrapper_transfer(ins)) return {};
        const auto action=std::string(m==ZYDIS_MNEMONIC_CALL ? "call @+0x" : "jmp @+0x")+hex_rva(ip);
        if (ins.raw.imm[0].is_relative) {
            const auto dest=std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s;
            if (dest<=0 || dest>=image.pe.image_size) return {};
            const auto addr=static_cast<std::uint32_t>(dest);
            if (addr==start || !image.readonly_section(addr,1,true)) return {};
            auto name=import_thunk_name(image,addr);
            if (name.empty()) name=image.export_label(addr);
            if (name.empty()) return {};
            return " ; if unchanged, "+action+" => +0x"+hex_rva(addr)+" ("+name+")";
        }
        const auto &op=v[0];
        const auto name=import_target(image,ip,ins,op);
        if (!name.empty()) return " ; if unchanged, "+action+" => "+name;
        if (!info.site || op.type!=ZYDIS_OPERAND_TYPE_MEMORY || op.size!=64 || ins.address_width!=64 ||
            op.mem.segment!=ZYDIS_REGISTER_DS || op.mem.index!=ZYDIS_REGISTER_NONE)
            return {};
        const bool direct=op.mem.base==ZYDIS_REGISTER_RIP;
        const auto object=direct ? static_address(image,ip,ins,op) :
                          callback_object(image,paths,info.site,std::span(prefix).first(n),op.mem.base);
        const auto offset=direct ? 0 : op.mem.disp.value;
        if (!object || offset<0 || offset>UINT32_MAX-*object) return {};
        const auto slot=*object+static_cast<std::uint32_t>(offset);
        if (slot==info.global) return {};
        auto target=slots.get(slot);
        const auto condition=target ? " ; if unchanged, " : " ; if both slots unchanged, ";
        if (!target) target=relocated_initial(image,slots,slot);
        if (!target) return {};
        const auto label=image.export_label(*target);
        auto location=image.data_operand(*object);
        if (offset) location+="+0x"+hex_rva(static_cast<std::uint32_t>(offset));
        return condition+action+" via ["+location+"] => +0x"+hex_rva(*target)+(label.empty() ? "" : " ("+label+")");
    }
    return {};
}

// A fall-through instruction is usable only when there is no other
// entry at the join, including calls and recovered indirect edges.
using OpIter=std::span<const FlowInstruction>::iterator;
bool previous_selector(const Image &image,FunctionRegions::Span function,const TransferPaths &paths,
                       OpIter &it,ZydisDecodedInstruction &ins,ZydisDecodedOperand (&v)[ZYDIS_MAX_OPERAND_COUNT]) {
    if (it[-1].flow!=Flow::Next || it[-1].no_return || it[-1].ip<function.first ||
        it->ip-it[-1].ip!=it[-1].length || paths.root(it->ip)) return false;
    bool incoming=false;
    if (!paths.predecessors(it->ip,[&](auto){incoming=true;}) || incoming) return false;
    --it;
    return intel_decoder().read_data(image.at(it->ip,true),ins,v) && ins.length==it->length;
}

// Trace both operands of CMOVZ back to the equality and replacement.
// A compare on a wider register cannot exclude a value of its low byte.
std::string remapped_input(const Image &image,FunctionRegions::Span function,const TransferPaths &paths,
                           OpIter begin,OpIter it,std::uint32_t load,std::span<const std::uint32_t> targets,
                           ZydisRegister input,ZydisRegister replacement,unsigned width,DispatchPreview *preview) {
    auto parent=[](ZydisRegister r){return ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r);};
    if (parent(replacement)==input) return {};
    const auto mask=width==64 ? UINT64_MAX : (UINT64_C(1)<<width)-1;
    std::optional<std::uint64_t> from,to;
    std::uint32_t test=0;
    ZydisRegister compared=ZYDIS_REGISTER_NONE;
    for (unsigned steps=0;steps<12 && it!=begin;++steps) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
        if (!previous_selector(image,function,paths,it,ins,v)) return {};
        const auto m=ins.mnemonic;
        for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &op=v[i];
            if (op.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(op.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            if (!from && parent(op.reg.value)==input) return {};
            if (to || parent(op.reg.value)!=parent(replacement)) continue;
            if (i || (op.size!=32 && op.size!=64) || ins.operand_count_visible!=2) return {};
            if (m==ZYDIS_MNEMONIC_MOV && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) to=v[1].imm.value.u&mask;
            else if ((m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) &&
                     v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].reg.value==op.reg.value) to=0;
            else return {};
        }
        const auto *f=ins.cpu_flags;
        if (!from && f && ((f->modified|f->set_0|f->set_1|f->undefined)&ZYDIS_CPUFLAG_ZF)) {
            if (ins.operand_count_visible!=2 || v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                v[0].size!=width || parent(v[0].reg.value)!=input ||
                (v[0].reg.value>=ZYDIS_REGISTER_AH && v[0].reg.value<=ZYDIS_REGISTER_BH)) return {};
            if (m==ZYDIS_MNEMONIC_CMP && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) from=v[1].imm.value.u&mask;
            else if (m==ZYDIS_MNEMONIC_TEST && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                     v[1].reg.value==v[0].reg.value) from=0;
            else return {};
            test=it->ip;
            compared=v[0].reg.value;
        }
        if (!from || !to) continue;
        if (*to==*from || *from>=targets.size() || *to>=targets.size() ||
            std::any_of(targets.begin(),targets.end(),[&](auto target){return target>it->ip && target<=load;})) return {};
        if (preview) {
            preview->remapped=static_cast<int>(*from);
            preview->replacement=static_cast<int>(*to);
        }
        return std::string(" ; ")+ZydisRegisterGetString(compared)+"=="+std::to_string(*from)+
               " @+0x"+hex_rva(test)+" => ["+std::to_string(*to)+"] +0x"+hex_rva(targets[*to]);
    }
    return {};
}

// Invert a straight-line selector calculation for the displayed rows.
// The source register denotes its value immediately before the named
// instruction. Neither the input range nor any case is assumed reachable.
std::string normalized_input(const Image &image,FunctionRegions::Span function,const DispatchInput &info,
                             std::span<const FlowInstruction> ops,const TransferPaths &paths,
                             std::span<const std::uint32_t> targets,ZydisRegister index,DispatchPreview *preview) {
    if (info.load<=function.first || info.load>=function.second) return {};
    auto it=std::lower_bound(ops.begin(),ops.end(),info.load,[](const auto &op,auto ip){return op.ip<ip;});
    if (it==ops.end() || it->ip!=info.load || (it+1!=ops.end() && it[1].ip-it->ip<it->length)) return {};
    auto parent=[](ZydisRegister reg) {return ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,reg);};
    auto source=index;
    unsigned width=64;
    std::uint64_t first=0,last=targets.size()-1;
    bool contiguous=true;
    auto start=info.load;
    for (unsigned steps=0;steps<12 && it!=ops.begin();++steps) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
        if (!previous_selector(image,function,paths,it,ins,v)) break;
        const auto wanted=parent(source);
        if (std::none_of(v,v+ins.operand_count,[&](const auto &op) {
                return op.type==ZYDIS_OPERAND_TYPE_REGISTER && (op.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
                       parent(op.reg.value)==wanted;
            })) continue;
        if (ins.operand_count_visible!=2 || v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            parent(v[0].reg.value)!=wanted) break;
        // Constant low parts, zero extension and bit masks can make a
        // physical row impossible even when the full selector is unknown.
        // Carry the closest such constraint backwards through additions
        // only. Higher bits cannot affect a low dword addition.
        if (preview && !preview->test_mask && width>=32 && (v[0].actions&ZYDIS_OPERAND_ACTION_WRITE)) {
            const bool high=v[0].reg.value>=ZYDIS_REGISTER_AH && v[0].reg.value<=ZYDIS_REGISTER_BH;
            const auto bits=high ? 0xff00u : v[0].size==8 ? 0xffu : v[0].size==16 ? 0xffffu : UINT32_MAX;
            std::uint32_t mask=0,value=0;
            if (v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                const auto imm=std::uint32_t(v[1].imm.value.u)<<(high ? 8 : 0);
                if (ins.mnemonic==ZYDIS_MNEMONIC_MOV) {mask=bits; value=imm&mask;}
                if (ins.mnemonic==ZYDIS_MNEMONIC_AND) mask=bits&~imm;
                if (ins.mnemonic==ZYDIS_MNEMONIC_OR) value=mask=bits&imm;
            } else if (ins.mnemonic==ZYDIS_MNEMONIC_MOVZX && (v[1].size==8 || v[1].size==16)) {
                mask=bits&~((1u<<v[1].size)-1);
            }
            if (mask && !std::ranges::any_of(targets,[&](auto ip){return ip>it->ip && ip<=info.load;})) {
                preview->test_mask=mask;
                preview->test_value=value;
                preview->test_bias=static_cast<std::uint32_t>(first);
            }
        }
        if (v[0].size!=32 && v[0].size!=64) break;
        width=std::min<unsigned>(width,v[0].size);
        if (contiguous && !first && ins.mnemonic==ZYDIS_MNEMONIC_CMOVZ && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER)
            return remapped_input(image,function,paths,ops.begin(),it,info.load,targets,wanted,v[1].reg.value,width,preview);
        if (width<32 || !(v[0].actions&ZYDIS_OPERAND_ACTION_WRITE)) break;
        const auto mask=width==64 ? UINT64_MAX : std::uint64_t(UINT32_MAX);
        if (last>mask) return {};
        const auto m=ins.mnemonic;
        auto input=v[0].reg.value;
        std::uint64_t adjustment=0;
        if ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            adjustment=m==ZYDIS_MNEMONIC_SUB ? v[1].imm.value.u : 0-v[1].imm.value.u;
        } else if (m==ZYDIS_MNEMONIC_LEA && ins.address_width==64 &&
                   v[1].mem.index==ZYDIS_REGISTER_NONE && v[1].mem.base!=ZYDIS_REGISTER_NONE) {
            input=v[1].mem.base;
            adjustment=0-static_cast<std::uint64_t>(v[1].mem.disp.value);
        } else if (m==ZYDIS_MNEMONIC_MOVZX && (v[1].size==8 || v[1].size==16)) {
            if (last>=(1u<<v[1].size)) return {};
            if (v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER) break;
            source=v[1].reg.value;
            start=it->ip;
            if (first || (source>=ZYDIS_REGISTER_AH && source<=ZYDIS_REGISTER_BH)) break;
            width=v[1].size;
            continue;
        } else if (m==ZYDIS_MNEMONIC_MOV && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].size==v[0].size)
            input=v[1].reg.value;
        else break;
        if (ZydisRegisterGetClass(parent(input))!=ZYDIS_REGCLASS_GPR64) break;
        source=ZydisRegisterEncode(width==64 ? ZYDIS_REGCLASS_GPR64 : ZYDIS_REGCLASS_GPR32,
                                   ZydisRegisterGetId(parent(input)));
        start=it->ip;
        first=(first+adjustment)&mask;
        last=(last+adjustment)&mask;
        if (last<first) contiguous=false; // Keep checking necessary bits across wraparound.
    }
    // Candidate rows have intentionally not been added to predecessors.
    // Reject a candidate that could itself bypass part of this calculation.
    if (!contiguous || !first || std::any_of(targets.begin(),targets.end(),[&](auto ip){return ip>start && ip<=info.load;}))
        return {};
    if (preview) {
        preview->input=ZydisRegisterGetString(source);
        preview->bias=first;
    }
    std::string rows="0",values="0x"+hex_rva(first);
    if (last!=first) {
        rows+=".."+std::to_string(targets.size()-1);
        values+="..0x"+hex_rva(last);
    }
    return " ; ["+rows+"] from "+ZydisRegisterGetString(source)+"="+values+" @+0x"+hex_rva(start);
}

// This is a conditional evaluation of the encoded expression, not an
// inference about the selector domain. Never attach these rows to the CFG.
std::optional<std::uint32_t> checked_arm(const Image &image,FunctionRegions::Span function,
        std::uint32_t base,std::span<const FlowInstruction> ops,const std::uint8_t *data) {
    const auto addr=std::int64_t(base)+load_word<std::int32_t>(data);
    if (addr<function.first || addr>=function.second) return {};
    const auto ip=static_cast<std::uint32_t>(addr);
    if (!valid_arm(image,function,ops,ip)) return {};
    return ip;
}

std::string relative_targets(const Image &image,FilePointers &slots,FunctionRegions::Span function,
                             const DispatchInput &info,std::span<const FlowInstruction> ops,
                             DispatchPreview *output,const TransferPaths &paths) {
    if (!info.relative || info.index<0) return {};
    const auto *section=image.readonly_section(info.relative,4);
    if (!section) return {};
    const auto bytes=image.at(info.relative);
    std::array<std::uint32_t,relative_preview> buffer;
    unsigned count=0;
    for (;count<buffer.size() && (count+1)*4<=bytes.size();++count) {
        const auto ip=checked_arm(image,function,info.relative,ops,bytes.data()+4*count);
        if (!ip) break;
        buffer[count]=*ip;
    }
    if (count>=4 && info.site) {
        ZydisDecodedInstruction transfer;
        if (intel_decoder().read(image.at(info.site,true),transfer,nullptr))
            count=relative_preview_slots(image,info.site+transfer.length,function.second,info.relative,count);
    }
    if (!count || !slots.fixed_word(info.relative,4*count)) return {};
    const std::span targets(buffer.data(),count);
    const auto reg=ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,static_cast<ZyanU8>(info.index));
    std::string text=" ; if ";
    text+=ZydisRegisterGetString(reg);
    text+="=";
    for (unsigned i=0,groups=0;i<targets.size();++groups) {
        if (groups==5) {text+=", ...["+std::to_string(targets.size()-1)+"]";break;}
        if (i) text+=", ";
        const auto first=i;
        while (++i<targets.size() && targets[i]==targets[first]) {}
        text+=std::to_string(first);
        if (i>first+1) text+=".."+std::to_string(i-1);
        text+=" => +0x"+hex_rva(targets[first]);
    }
    // The first rows are a preview. A conditionally recovered index may
    // lie outside it, so keep that evidence visible at the dispatch site.
    if (info.abi_indices) {
        unsigned shown=0;
        for (unsigned i=0;i<std::min(64u,count);++i) if (info.abi_indices&(UINT64_C(1)<<i)) {
            if (shown==2) {text+=", ...";break;}
            text+=shown++ ? ", " : " ; assuming ABI ";
            text+="["+std::to_string(i)+"] => +0x"+hex_rva(targets[i]);
        }
    }
    text+=normalized_input(image,function,info,ops,paths,targets,reg,output);
    if (count==relative_preview) text+=" (preview)";
    if (output) {
        output->count=count;
        output->index_load=info.load;
        output->selector=info.index;
    }
    return text;
}
} // namespace

unsigned relocated_pointer_run(const Image &image,std::uint32_t first,unsigned count,unsigned extent) {
    if (first<16 || (first&7) || count<2 || count>256 || extent<=count ||
        std::uint64_t(first)+std::uint64_t(extent)*8>image.pe.image_size) return 0;
    // Require exactly one DIR64 per pointer. Reject a run cut out of
    // another array, partial overlap, or another fixup in a boundary word.
    const auto end=first+count*8;
    bool local=extent<=256;
    const auto limit=local ? first+extent*8 : end+8;
    std::bitset<256> seen;
    unsigned pointers=0;
    const bool valid=relocation_entries(image,(first-15)&~4095u,(limit-1)&~4095u,
        [&](std::uint32_t ip,unsigned type) {
            if (ip<first-15 || ip>=limit) return true;
            if (ip<first || (ip>=end && ip<end+8)) return false;
            const auto n=(ip-first)/8;
            if ((ip&7) || type!=10 || seen.test(n)) {
                // A bad suffix cannot justify a closed local graph,
                // but does not invalidate the verified prefix.
                local=false;
                return ip>=end;
            }
            seen.set(n);
            pointers+=ip<end;
            return true;
        });
    if (!valid || pointers!=count) return 0;
    return local ? extent : count;
}

bool valid_arm(const Image &image,FunctionRegions::Span function,std::span<const FlowInstruction> ops,std::uint32_t ip) {
    if (ip<function.first || ip>=function.second) return false;
    const auto it=std::lower_bound(ops.begin(),ops.end(),ip,[](const auto &op,auto rva){return op.ip<rva;});
    if (it!=ops.begin() && ip-it[-1].ip<it[-1].length) return false;
    ZydisDecodedInstruction ins;
    return intel_decoder().read(image.at(ip,true),ins,nullptr) && ins.length<=function.second-ip &&
           (it==ops.end() || it->ip==ip || it->ip-ip>=ins.length);
}

std::string vptr_name(const Image &image,std::uint32_t address) {
    if (!image.dispatch_catalog) return {};
    const auto &tables=image.dispatch_catalog->tables;
    const auto it=std::lower_bound(tables.begin(),tables.end(),address,
        [](const Table &t,auto rva){return t.address<rva;});
    if (it==tables.end() || it->address!=address) return {};
    return it->top ? it->type+"@+0x"+hex_rva(-it->top) : it->type;
}

// A requested subscript is an expression evaluation, independent of
// the sample used for display. Never scan or allocate the intervening rows.
std::optional<std::uint32_t> conditional_target(const Image &image,FilePointers &slots,FunctionRegions::Span function,
        std::uint32_t base,std::span<const FlowInstruction> ops,std::uint32_t index) {
    const auto offset=std::uint64_t(index)*4;
    if (base+offset+4>image.pe.image_size || !image.readonly_section(base,offset+4)) return {};
    const auto slot=base+static_cast<std::uint32_t>(offset);
    if (!slots.fixed_word(slot,4)) return {};
    return checked_arm(image,function,base,ops,image.at(slot).data());
}

std::string dispatch_evidence(const Image &image,FilePointers &slots,FunctionRegions::Span function,
                              const DispatchInput &info,std::span<const FlowInstruction> ops,
                              DispatchPreview *conditional,const TransferPaths &paths) {
    if (info.relative) return relative_targets(image,slots,function,info,ops,conditional,paths);
    if (info.local_comparison)
        return info.receiver>=0 ? virtual_targets(image,slots,function.first,info,conditional,ops) : std::string{};
    auto note=info.excluded ? " ; != +0x"+hex_rva(info.excluded) : std::string{};
    if (info.abi_exclusion) note+=" (ABI)";
    if (info.compared && !info.excluded) return note;
    // Walking back past initialization may also find the allocator.
    // Prefer a later vptr store on this receiver. A helper which did not
    // establish a table must not hide a useful factory result either.
    if (info.constructor) {
        auto stores=returned_receiver(image,slots,info,true);
        if (!stores.empty() || !info.getter) return note+stores;
    }
    if (info.getter) return note+returned_receiver(image,slots,info,false);
    if (info.instance) return note+callback_writes(image,slots,info,conditional);
    if (info.global) {
        if (!image.symbols && !image.guard_slots().overlaps(info.global)) {
            const auto name=image.import_slot_name(info.global);
            if (!name.empty()) return note+" ; import "+name;
        }
        const auto initial=relocated_initial(image,slots,info.global);
        if (initial && *initial!=info.excluded) {
            note+=" ; initial +0x"+hex_rva(*initial)+" (writable)";
            note+=initial_transfer(image,slots,paths,info,*initial);
        }
        note+=callback_writes(image,slots,info,conditional);
    } else {
        if (info.receiver>=0) {
            auto targets=virtual_targets(image,slots,function.first,info,conditional,ops);
            if (!targets.empty()) return note+targets;
        }
        if (conditional && info.descriptor[0] && !info.compared && !info.excluded &&
            image.xref_dirs.relocations.present) {
            auto targets=descriptor_targets(image,slots,info,*conditional);
            if (!targets.empty()) return note+targets;
        }
        if (info.receiver<0) note+=field_targets(image,slots,function,info,ops,paths,conditional);
    }
    return note;
}
} // namespace xref
} // namespace dfa::native
