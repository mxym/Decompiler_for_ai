#include "container_summary.hpp"
#include "../native_image.hpp"

#include <array>
#include <ranges>

namespace dfa::native::discovery {
namespace {
using Language=DebugTypes::RecordLanguage;
using Record=DebugTypes::RecordLayout;
using Member=DebugTypes::Member;
using View=std::string_view;

constexpr std::string_view cpp_templates[]{"vector","basic_string","span","basic_string_view"};

bool specialization(View name,View base) {
    return name.starts_with(base) && name.size()>base.size()+2 && name[base.size()]=='<' && name.ends_with('>');
}

bool could_be_container(Language language,View name) {
    if (language==Language::Rust)
        return name=="String" || specialization(name,"Vec") || name=="&str" || name=="&mut str" ||
            ((name.starts_with("&[") || name.starts_with("&mut [")) && name.ends_with(']'));
    // CodeView names include the namespace. DWARF filters before walking
    // the actual namespace DIEs.
    if (name.starts_with("std::")) name.remove_prefix(5);
    if (name.starts_with("__cxx11::")) name.remove_prefix(9);
    return std::ranges::any_of(cpp_templates,[&](View base){return specialization(name,base);});
}

std::vector<View> template_arguments(View name,View base) {
    if (!specialization(name,base)) return {};
    auto text=name.substr(base.size()+1,name.size()-base.size()-2);
    std::vector<View> args;
    unsigned depth=0;
    std::size_t start=0;
    for (std::size_t i=0;i<text.size();++i) {
        const auto c=text[i];
        if (c=='<') ++depth;
        else if (c=='>') {
            if (!depth) return {};
            --depth;
        }
        if (depth || c!=',') continue;
        args.push_back(text.substr(start,i-start));
        start=i+1;
    }
    if (depth) return {};
    args.push_back(text.substr(start));
    for (auto &arg:args) {
        const auto first=arg.find_first_not_of(' '),last=arg.find_last_not_of(' ');
        if (first==arg.npos) return {};
        arg=arg.substr(first,last-first+1);
    }
    return args;
}

View cpp_element(View type) {
    if (type.starts_with("const ")) type.remove_prefix(6);
    if (type.ends_with(" const")) type.remove_suffix(6);
    if (type=="char" || type=="wchar_t" || type=="char8_t" || type=="char16_t" || type=="char32_t") return type;
    if (type=="signed char") return "i8";
    if (type=="unsigned char") return "u8";
    if (type=="short" || type=="short int") return "i16";
    if (type=="unsigned short" || type=="short unsigned int") return "u16";
    if (type=="int") return "i32";
    if (type=="unsigned int") return "u32";
    if (type=="long long" || type=="long long int" || type=="__int64") return "i64";
    if (type=="unsigned long long" || type=="long long unsigned int" || type=="unsigned __int64") return "u64";
    if (type=="float") return "f32";
    if (type=="double") return "f64";
    return {};
}

View rust_element(View type) {
    constexpr View scalars[]{"u8","i8","u16","i16","u32","i32","u64","i64","f32","f64"};
    return std::ranges::find(scalars,type)==std::end(scalars) ? View{} : type;
}

bool pointer_type(View type,View scalar) {
    if (!type.ends_with('*') || scalar.empty()) return false;
    type.remove_suffix(1);
    if (scalar=="char") return type=="char" || type=="i8" || type=="u8";
    if (scalar=="wchar_t") return type=="wchar_t" || type=="u16" || type=="i32";
    if (scalar=="char8_t") return type=="u8";
    if (scalar=="char16_t") return type=="u16";
    if (scalar=="char32_t") return type=="u32";
    return type==scalar;
}

constexpr unsigned any_word_offset=UINT32_MAX;
struct Field {
    View role,name,type;
    unsigned offset;
    bool pointer=false;
};
struct Match {
    View family,ownership;
    std::vector<std::pair<View,const Member *>> fields;
};

Match exact(const Record &record,View family,View ownership,unsigned bytes,std::initializer_list<Field> fields) {
    if (record.bytes!=bytes || record.members.size()!=fields.size()) return {};
    Match match{family,ownership,{}};
    for (const auto &want:fields) {
        const auto it=std::ranges::find_if(record.members,[&](const auto &field) {
            return field.field.name==want.name && (want.offset==any_word_offset ? field.offset%8==0 : field.offset==want.offset);
        });
        if (it==record.members.end() || it->array_count || it->bit_size || !it->field.enumeration.empty() ||
            (want.pointer ? !pointer_type(it->field.type,want.type) : it->field.type!=want.type) ||
            (want.type.starts_with("bits") ? !it->union_id : it->union_id!=0)) return {};
        if (want.offset==any_word_offset && (it->offset>record.bytes-8 ||
            std::ranges::any_of(match.fields,[&](auto field){return field.second->offset==it->offset;}))) return {};
        match.fields.emplace_back(want.role,&*it);
    }
    return match;
}

bool default_template(View type,View name,View element) {
    auto args=template_arguments(type,name);
    return args.size()==1 && args[0]==element;
}

Match cpp(const Record &record) {
    View name=record.name;
    if (!name.starts_with("std::")) return {};
    name.remove_prefix(5);
    const bool cxx11=name.starts_with("__cxx11::");
    if (cxx11) name.remove_prefix(9);
    for (auto base:cpp_templates) {
        const auto args=template_arguments(name,base);
        if (args.empty()) continue;
        const auto element=cpp_element(args[0]);
        if (element.empty() || (cxx11 && base!="basic_string")) return {};
        if (base=="vector") {
            if (args.size()!=2 || !default_template(args[1],"std::allocator",args[0])) return {};
            if (record.source==DebugTypes::RecordSource::Pdb)
                return exact(record,"std::vector","owning",24,{
                    {"begin","_Mypair._Myval2._Myfirst",element,0,true},
                    {"end","_Mypair._Myval2._Mylast",element,8,true},
                    {"capacity end","_Mypair._Myval2._Myend",element,16,true}});
            return exact(record,"std::vector","owning",24,{
                {"begin","_M_impl._M_start",element,0,true},
                {"end","_M_impl._M_finish",element,8,true},
                {"capacity end","_M_impl._M_end_of_storage",element,16,true}});
        }
        if (base=="span") {
            if (args.size()!=2 || args[1]!="18446744073709551615") return {};
            if (record.source==DebugTypes::RecordSource::Pdb)
                return exact(record,"std::span","borrowed",16,{
                    {"data","_Mydata",element,0,true},{"size","_Mysize","u64",8}});
            return exact(record,"std::span","borrowed",16,{
                {"data","_M_ptr",element,0,true},{"size","_M_extent._M_extent_value","u64",8}});
        }
        if (args.size()<2 || !default_template(args[1],"std::char_traits",args[0])) return {};
        if (base=="basic_string_view") {
            if (args.size()!=2) return {};
            if (record.source==DebugTypes::RecordSource::Pdb)
                return exact(record,"std::basic_string_view","borrowed",16,{
                    {"data","_Mydata",element,0,true},{"length","_Mysize","u64",8}});
            return exact(record,"std::basic_string_view","borrowed",16,{
                {"length","_M_len","u64",0},{"data","_M_str",element,8,true}});
        }
        if (args.size()!=3 || !default_template(args[2],"std::allocator",args[0])) return {};
        if (record.source==DebugTypes::RecordSource::Pdb)
            return exact(record,"std::basic_string","owning",32,{
                {"storage union","_Mypair._Myval2._Bx","bits128",0},
                {"length","_Mypair._Myval2._Mysize","u64",16},{"capacity","_Mypair._Myval2._Myres","u64",24}});
        if (cxx11)
            return exact(record,"std::basic_string","owning",32,{
                {"data","_M_dataplus._M_p",element,0,true},{"length","_M_string_length","u64",8},
                {"storage union","<anonymous union>","bits128",16}});
        return {};
    }
    return {};
}

Match rust(const Record &record) {
    const View name=record.name;
    const bool string=name=="alloc::string::String";
    const auto args=template_arguments(name,"alloc::vec::Vec");
    if (string || (args.size()==2 && args[1]=="alloc::alloc::Global")) {
        const auto scalar=string ? "u8" : rust_element(args[0]);
        if (scalar.empty()) return {};
        const auto family=string ? "Rust String" : "Rust Vec";
        const auto ptr=string ? "vec.buf.inner.ptr.pointer.pointer" : "buf.inner.ptr.pointer.pointer";
        const auto cap=string ? "vec.buf.inner.cap.__0" : "buf.inner.cap.__0";
        const auto len=string ? "vec.len" : "len";
        if (auto layout=exact(record,family,"owning",24,{
                {"data",ptr,"u8",any_word_offset,true},{"capacity",cap,"u64",any_word_offset},
                {"length",len,"u64",any_word_offset}}); !layout.fields.empty()) return layout;
        return exact(record,family,"owning",24,{
            {"data",string ? "vec.buf.ptr.pointer.pointer" : "buf.ptr.pointer.pointer",scalar,any_word_offset,true},
            {"capacity",string ? "vec.buf.cap" : "buf.cap","u64",any_word_offset},
            {"length",len,"u64",any_word_offset}});
    }
    if (record.reference!=DebugTypes::RecordReference::Value) return {};
    if (name=="&str" || name=="&mut str")
        return exact(record,"Rust str","borrowed",16,{{"data","data_ptr","u8",0,true},{"length","length","u64",8}});
    const auto prefix=name.starts_with("&[") ? 2u : name.starts_with("&mut [") ? 6u : 0u;
    if (prefix && name.size()>prefix+1 && name.ends_with(']')) {
        const auto scalar=rust_element(name.substr(prefix,name.size()-prefix-1));
        if (!scalar.empty())
            return exact(record,"Rust slice","borrowed",16,{{"data","data_ptr",scalar,0,true},{"length","length","u64",8}});
    }
    return {};
}

void append(std::vector<NativeLine> &rows,const Record &record,std::uint32_t root,bool full) {
    const auto match=record.language==Language::Cpp ? cpp(record) : rust(record);
    if (match.fields.empty()) return;
    using Binding=DebugTypes::RecordBinding;
    using Reference=DebugTypes::RecordReference;
    const auto source=record.source==DebugTypes::RecordSource::Pdb ? "PDB" : "DWARF";
    const auto binding=record.binding==Binding::Parameter ? "parameter " : record.binding==Binding::Local ? "local " : "result";
    auto text=std::string("container[")+source+"] "+binding+record.variable+" "+std::string(match.family)+
        " "+std::string(match.ownership)+" storage";
    if (record.reference==Reference::Pointer) text+=" (declared pointee)";
    if (record.reference==Reference::Reference) text+=" (declared referent)";
    if (full) {
        text+=" ["+record.name+", "+std::to_string(record.bytes)+" bytes";
        for (const auto &[role,member]:match.fields)
            text+=", "+std::string(role)+" +0x"+hex_rva(member->offset)+" "+member->field.name+" "+member->field.type;
        text+="]";
    }
    rows.emplace_back(root,std::move(text));
}
}

std::vector<NativeLine> container_summary(const Image &image,std::uint32_t root,bool full) {
    std::vector<NativeLine> rows;
    if (image.dump || (image.is_elf() ? image.pe.machine!=62 : image.symbols || !image.pe.pe64 || image.pe.machine!=0x8664))
        return rows;
    if (auto *pdb=image.local_pdb();pdb && pdb->available()) {
        for (const auto &record:pdb->record_layouts(image,root,could_be_container)) append(rows,record,root,full);
        return rows;
    }
    if (!image.debug) image.debug=std::make_unique<DebugTypes>(image);
    for (const auto &record:image.debug->record_layouts(image,root,could_be_container)) append(rows,record,root,full);
    return rows;
}
}
