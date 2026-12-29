#include "native_project.hpp"
#include "native_function.hpp"
#include "dfa/utf8.hpp"
#include <algorithm>
#include <fstream>
#include <limits>
#include <stdexcept>

namespace dfa::native {
namespace {
using View=std::string_view;
using U32=std::uint32_t;
View trim(View s) {
    const auto first=s.find_first_not_of(" \t\r");
    return first==s.npos ? View{} : s.substr(first,s.find_last_not_of(" \t\r")-first+1);
}
bool alpha(char c) { return (c>='a' && c<='z') || (c>='A' && c<='Z') || c=='_'; }
bool digit(char c) { return c>='0' && c<='9'; }
bool word(char c) { return alpha(c) || digit(c); }
bool identifier(View s) {
    return !s.empty() && s.size()<=96 && alpha(s.front()) && std::all_of(s.begin()+1,s.end(),word);
}
bool member_path(View s) {
    if (s.size()>256) return false;
    for (;;) {
        const auto end=s.find('.');
        if (!identifier(s.substr(0,end))) return false;
        if (end==s.npos) return true;
        s.remove_prefix(end+1);
    }
}
bool reserved(View name) {
    return name=="entry" || name=="L" || Image::number(name) || name.starts_with("sub_") ||
           name.starts_with("fn_") || (name.starts_with('L') && Image::number(name.substr(1)));
}
std::optional<U32> number(View s) {
    U32 n=0;
    const bool hex=s.starts_with("0x") || s.starts_with("0X");
    if (hex) s.remove_prefix(2);
    if (s.empty()) return {};
    const auto end=s.data()+s.size();
    auto r=std::from_chars(s.data(),end,n,hex ? 16 : 10);
    if (r.ec!=std::errc{} || r.ptr!=end) return {};
    return n;
}
unsigned width(View type,bool parameter=false,bool (*valid)(View)=identifier) {
    if (parameter && type.ends_with('&') && type!="void&" && valid(type.substr(0,type.size()-1))) return 64;
    if (type.ends_with('*')) {
        unsigned depth=0;
        do {
            if (++depth>8) return 0;
            type.remove_suffix(1);
        } while (type.ends_with('*'));
        return valid(type) ? 64 : 0;
    }
    if (type=="u8" || type=="i8" || type=="bool") return 8;
    if (type=="u16" || type=="i16") return 16;
    if (type=="u32" || type=="i32") return 32;
    if (type=="u64" || type=="i64") return 64;
    return 0;
}
// A typed signed name would change the value of a zero-extended word.
// The expression has lost the load's address. Reconnect it only for a
// complete single-read leaf: the ABI-bound field path and displacement
// must agree, and the accumulator must reach RET without another input.
// Bound promotion to int too, not just the machine's final result width.
bool word_sum(const FunctionCode &code,U32 entry,unsigned bits,U32 offset,View field) {
    if ((bits!=32 && bits!=64) || !code.bound || code.inferred || code.fragment || code.windowed ||
        code.overlap || code.has_targets || code.back_edge || !code.partial.empty() || code.resume_rva ||
        !code.switches.empty() || !code.jumps.empty() || !code.field_casts.empty() || code.ops.size()>64) return false;
    const auto reg=bits==32 ? ZYDIS_REGISTER_EAX : ZYDIS_REGISTER_RAX;
    std::uint64_t next=entry,room=INT32_MAX-UINT16_MAX;
    bool loaded=false,added=false;
    for (const auto &[ip,op]:code.ops) {
        const auto &ins=op.ins;
        if (ip!=next || op.incoming || op.non_branch_entry || op.no_return ||
            ins.address_width!=64 || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) return false;
        next+=ins.length;
        if (ip==entry && ins.mnemonic==ZYDIS_MNEMONIC_ENDBR64 && ins.length==4) continue;
        if (ins.mnemonic==ZYDIS_MNEMONIC_RET)
            return added && ins.length==1 && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
                   ip==code.ops.rbegin()->first && next==*code.bound;
        if (ins.raw.prefix_count && (ins.raw.prefix_count!=1 || (ins.raw.prefixes[0].value&0xf0)!=0x40))
            return false;
        if (!ins.operand_count_visible || op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            op.ops[0].reg.value!=reg) return false;
        if (!loaded) {
            if (ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX || ins.operand_count_visible!=2 ||
                !op.names || op.names->address_base || op.names->floating_bits || op.names->field!=field)
                return false;
            const auto &v=op.ops[1];
            if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.actions!=ZYDIS_OPERAND_ACTION_READ || v.size!=16 ||
                v.mem.type!=ZYDIS_MEMOP_TYPE_MEM || v.mem.segment!=ZYDIS_REGISTER_DS ||
                v.mem.index!=ZYDIS_REGISTER_NONE || v.mem.base==ZYDIS_REGISTER_NONE || v.mem.disp.value!=offset)
                return false;
            loaded=true;
            continue;
        }
        std::uint64_t step=1;
        if (ins.mnemonic==ZYDIS_MNEMONIC_ADD && ins.operand_count_visible==2) {
            const auto &imm=op.ops[1];
            if (imm.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || (imm.size!=8 && imm.size!=32) ||
                (imm.size==8 && imm.imm.value.u>INT8_MAX)) return false;
            step=imm.imm.value.u;
        } else if (ins.mnemonic!=ZYDIS_MNEMONIC_INC || ins.operand_count_visible!=1) return false;
        if (step>room) return false;
        room-=step;
        added=true;
    }
    return false;
}
} // namespace

std::unique_ptr<Project> Project::read(const std::filesystem::path &path,const Image &image) {
    std::ifstream input(path,std::ios::binary);
    if (!input) throw std::invalid_argument("could not open project file");
    auto result=std::make_unique<Project>();
    std::string line;
    unsigned index=0;
    while (std::getline(input,line)) {
        ++index;
        View s=line;
        if (index==1 && s.starts_with("\xef\xbb\xbf")) s.remove_prefix(3);
        if (s.ends_with('\r')) s.remove_suffix(1);
        try {
            if (!valid_utf8(s) || std::any_of(s.begin(),s.end(),[](unsigned char c) {
                return (c<32 && c!='\t') || c==127;
            })) throw std::invalid_argument("expected a UTF-8 text line");
            s=trim(s);
            if (!s.empty() && !s.starts_with('#')) result->parse(image,s);
        } catch (const std::invalid_argument &error) {
            throw std::invalid_argument("project line "+std::to_string(index)+": "+error.what());
        }
    }
    if (input.bad()) throw std::invalid_argument("could not read project file");
    return result;
}

std::unique_ptr<Project> Project::automatic(const Image &image,U32 entry,DebugTypes::ReturnHint *hint,bool read_locals,
                                            DebugTypes::EntryEvidence *evidence) {
    if (evidence) *evidence=DebugTypes::EntryEvidence::Unavailable;
    if (image.go_code(entry)) return {};
    if (!image.debug) image.debug=std::make_unique<DebugTypes>(image);
    DebugTypes::Locals locals;
    auto *local_data=hint && read_locals ? &locals : nullptr;
    // Only the foreground body consumes verified mixed inputs and
    // record results. Never export these as call hints.
    const bool registers=local_data && image.is_elf() && image.sysv_abi();
    const bool win64=local_data && !image.symbols;
    auto info=image.debug->lookup(image,entry,hint,local_data,registers,evidence);
    const char *origin="DWARF ";
    // Qualified names are permitted only for a matched local PDB.
    // Text project declarations keep their original identifier grammar.
    auto valid=identifier;
    const bool use_pdb=!info && !image.symbols && image.input_path;
    if (use_pdb) {
        if (!image.pdb) image.pdb=image.local_pdb();
        DebugTypes::ReturnHint other;
        auto pdb_evidence=DebugTypes::EntryEvidence::Unavailable;
        // A prototype used only to label a call needs no local records.
        info=image.pdb->lookup(image,entry,hint ? &other : nullptr,local_data,evidence ? &pdb_evidence : nullptr);
        if (evidence) *evidence=std::max(*evidence,pdb_evidence);
        if (hint) {
            if (info || (hint->known() && other.known() && (hint->bits!=other.bits || hint->kind!=other.kind)))
                *hint={};
            else if (!hint->known()) *hint=other;
        }
        origin="PDB ";
        valid=PdbTypes::valid_name;
    }
    // Never fill a gap or break a tie inside matching debug metadata from
    // the spelling of an export.
    if (hint && !info && !hint->known() && !image.debug->available() &&
        (!image.pdb || !image.pdb->available()))
        *hint=DebugTypes::ReturnHint::msvc_export(image,entry);
    if (!info || info->entry!=entry || info->parameters.size()>64) return {};
    const auto &name=info->result.name;
    const auto op=use_pdb ? PdbTypes::member_operator(name) : DebugTypes::member_operator(name);
    auto owner=use_pdb && local_data ? PdbTypes::template_owner(name) : View{};
    if (info->template_receiver) {
        if (!(registers || win64) || use_pdb || (!valid(name) && !info->destructor) || info->parameters.empty())
            return {};
        const View type=info->parameters.front().type;
        if (!type.ends_with(">*")) return {};
        owner=type.substr(0,type.size()-1);
    }
    if (owner.empty() && !valid(name) &&
        !(local_data && info->destructor) &&
        !(local_data && op.inputs && op.inputs+info->hidden_result==info->parameters.size())) return {};
    if (!owner.empty() && (info->parameters.empty() || info->parameters.front().name!="this" ||
                          info->parameters.front().type!=std::string(owner)+"*")) return {};
    auto result_bits=width(info->result.type,op.self_reference,valid);
    const bool fp_result=info->result.type=="f32" || info->result.type=="f64";
    if (info->hidden_result) {
        if (!(registers || win64) || (image.project && image.project->typed(entry)) ||
            result_bits || !valid(info->result.type) ||
            !info->result_member.empty() || !info->aliases.empty()) return {};
        if (info->result_after_this && (!use_pdb || info->parameters.empty() ||
                                       info->parameters.front().name!="this")) return {};
    } else if (!info->result_member.empty()) {
        if (!(registers || (win64 && !use_pdb)) || (image.project && image.project->typed(entry)) ||
            result_bits || info->result.type=="void" || !identifier(info->result.type) ||
            !identifier(info->result_member)) return {};
        result_bits=64;
    } else if (!info->packed_result.empty()) {
        if (registers || use_pdb || !local_data || result_bits || !identifier(info->result.type) ||
            (image.project && image.project->typed(entry))) return {};
        result_bits=64;
    } else if (fp_result) {
        if (!local_data || (image.project && image.project->typed(entry))) return {};
    } else if (!result_bits && info->result.type!="void") return {};
    auto result=std::make_unique<Project>();
    auto &item=result->items[entry];
    result->pdb_signature=use_pdb;
    result->debug_locals=std::move(locals);
    result->debug_linkage=std::move(info->linkage);
    item.label=info->result.name;
    item.result={info->result.type,item.label,result_bits};
    if (info->constructor || info->destructor) {
        if (!local_data || item.result.type!="void" || info->parameters.empty() ||
            info->parameters.front().name!="this") return {};
        // Keep the signature bound with zero scalar result bits. A copy of
        // this in RAX is physical evidence, not a source-level return.
        item.declaration=(info->destructor ? "destructor " : "constructor ")+item.label+"(";
    } else item.declaration=item.result.type+" "+item.label+"(";
    unsigned xmm=0;
    for (const auto &v:info->parameters) {
        const auto bits=!owner.empty() && item.parameters.empty() ? 64u : width(v.type,true,valid);
        const bool fp=(registers || win64) && (v.type=="f32" || v.type=="f64");
        if (!identifier(v.name) || (!bits && !fp) ||
            std::any_of(item.parameters.begin(),item.parameters.end(),[&](const auto &p){return p.name==v.name;}))
            return {};
        if (!item.parameters.empty()) item.declaration+=", ";
        item.declaration+=v.type+" "+v.name;
        if (fp) {
            const auto slot=item.parameters.size()+
                (info->hidden_result && item.parameters.size()>=unsigned(info->result_after_this));
            const auto lane=win64 ? slot : xmm;
            const bool stacked=win64 && lane>=4;
            item.declaration+=stacked ? "@rsp+"+std::to_string(8*(lane+1)) : "@xmm"+std::to_string(lane);
            // Keep a separate physical XMM map only for the floating
            // evaluator. In particular, don't close the Win64 GPR holes.
            if (fp_result && !stacked) {
                if (lane>=8) return {};
                result->floating_inputs.resize(lane+1);
                result->floating_inputs[lane]={v.name,v.type=="f32" ? 32u : 64u};
            }
            ++xmm;
        }
        item.parameters.push_back({v.type,v.name,bits});
    }
    item.declaration+=")";
    if (xmm) {
        // The declaration retains source order. Integer operands, field
        // paths and argN expressions are indexed by physical GPR slot.
        if (!info->aliases.empty()) return {};
        // The SysV erase and the Win64 holes can both hide source names
        // from parameter(). Reserve them before either projection.
        result->mixed=true;
        for (const auto &p:item.parameters) {
            const View name=p.name;
            if (name.size()<2 || name[0]!='v' || name[1]=='0') continue;
            const auto n=number(name.substr(1));
            if (n && *n && *n<=std::numeric_limits<U32>::digits)
                result->read_names|=U32{1}<<(*n-1);
        }
        if (!win64) std::erase_if(item.parameters,[](const auto &p){return p.floating();});
    }
    result->source=origin+item.declaration;
    if (!info->result.enumeration.empty()) result->source+=", return enum "+info->result.enumeration;
    for (const auto &param:info->parameters)
        if (!param.enumeration.empty()) result->source+=", "+param.name+" enum "+param.enumeration;
    if (info->hidden_result) {
        // Project operands and fields use physical GPR slots. Keep the
        // hidden pointer out of the declaration and out of typed calls.
        const auto slot=unsigned(info->result_after_this);
        if (item.parameters.size()<=slot || item.parameters.size()>(registers ? 5u : 16u)) return {};
        item.parameters.insert(item.parameters.begin()+slot,Variable{item.result.type+"*","sret",64});
        // Leave the layout bound with zero scalar result bits. Otherwise
        // a surviving copy of the buffer address could become "return sret".
        result->source+=", sret@";
        result->source+=registers ? "rdi" : (slot ? "rdx" : "rcx");
        result->source+=" (result address)";
    }
    if (!info->result_member.empty()) result->source+=", ."+info->result_member+" in RAX";
    if (!info->packed_result.empty()) result->source+=", RAX="+info->packed_result;
    // Adjacent fields usually belong to the same record. Keep the
    // validated owner while still checking the extent of every field.
    auto record=result->records.end();
    U32 record_bytes=0;
    for (auto &field:info->members) {
        auto &v=field.field;
        // Debug metadata may describe the storage of a named union without
        // telling us which alternative is active. Preserve the access size.
        auto bits=width(v.type,false,valid);
        if (field.array_count && v.type=="char") bits=8;
        if (field.array_count && v.type=="wchar_t") bits=16; // CodeView, Windows
        if (v.type=="f32") bits=32;
        if (v.type=="f64") bits=64;
        if (!bits && v.type.starts_with("bits")) {
            bits=number(View(v.type).substr(4)).value_or(0);
            if (bits%8 || bits>8u*1024*1024) return {};
        }
        if (record==result->records.end() || record->first!=field.record) {
            if (!valid(field.record) && (owner.empty() || field.record!=owner)) return {};
            record=result->records.try_emplace(field.record).first;
            record_bytes=0;
        }
        if (!member_path(v.name) || !bits) return {};
        if (field.record_bytes) {
            if (!record_bytes)
                record_bytes=result->record_sizes.try_emplace(field.record,field.record_bytes).first->second;
            if (record_bytes!=field.record_bytes) return {};
        }
        if (field.bit_size) {
            if (!record_bytes || field.bit_offset>=8 || field.bit_size>bits || bits>64 ||
                field.array_count || field.union_id || field.address_length || field.array_columns ||
                (v.type!="bool" && !v.type.starts_with("i") && !v.type.starts_with("u"))) return {};
            const auto first=std::uint64_t(field.offset)*8+field.bit_offset;
            const auto limit=first+field.bit_size;
            if (limit>std::uint64_t(record_bytes)*8) return {};
            auto &parts=result->bit_fields[field.record];
            const auto next=parts.lower_bound(first);
            if ((next!=parts.end() && next->first<limit) ||
                (next!=parts.begin() && std::prev(next)->first+std::prev(next)->second.width>first)) return {};
            parts.emplace_hint(next,first,BitField{field.bit_size,v.name,v.type.starts_with("i")});
            // Only a whole, independently addressable byte range can
            // replace an expression. Never take the address of it.
            if (field.bit_offset || (field.bit_size!=8 && field.bit_size!=16 &&
                field.bit_size!=32 && field.bit_size!=64) || v.type=="bool") continue;
            bits=field.bit_size;
            v.type=v.type.substr(0,1)+std::to_string(bits);
        }
        // Keep an entire fixed array in one interval. Never allocate one
        // layout node per element, even for multi-megabyte inline tables.
        Variable member{std::move(v.type),std::move(v.name),bits,field.array_count,field.union_id,
                        field.address_length,field.array_columns,std::move(v.enumeration)};
        if (field.array_count && (!field.record_bytes || member.storage() || !member.record().empty())) return {};
        if (field.array_columns && (!field.array_count || field.array_count%field.array_columns)) return {};
        const auto end=field.offset+member.bytes();
        if (end>UINT32_MAX) return {};
        if (field.record_bytes && end>record_bytes) return {};
        auto &fields=record->second;
        auto after=fields.empty() || fields.rbegin()->first<field.offset ?
            fields.end() : fields.lower_bound(field.offset);
        if ((after!=fields.end() && after->first<end) ||
            (after!=fields.begin() && std::prev(after)->first+std::prev(after)->second.bytes()>field.offset))
            return {};
        fields.emplace_hint(after,field.offset,std::move(member));
    }
    for (const auto &table:info->vtables) {
        if (!valid(table.record) || !valid(table.owner)) continue;
        auto &names=result->virtual_tables[table.record];
        const auto [it,inserted]=names.emplace(table.offset,table.owner);
        if (!inserted && it->second!=table.owner) it->second.clear();
    }
    for (auto &alias:info->aliases) {
        const auto *input=item.input(alias.argument);
        if (alias.begin>=alias.end || !input || input->record().empty() || !identifier(alias.record) ||
            !identifier(alias.reg) || !identifier(alias.local)) continue;
        result->aliases.push_back(std::move(alias));
    }
    // A full floating signature binds inputs and layouts. Its result
    // still needs the dedicated XMM0 width and exit checks.
    if (fp_result) {
        using Hint=DebugTypes::ReturnHint;
        *hint={Hint::Kind::Float,info->result.type=="f32" ? 32u : 64u,
               use_pdb ? Hint::Source::Pdb : Hint::Source::Dwarf};
    }
    return result;
}

void Project::parse(const Image &image,View line) {
    const auto split=line.find_first_of(" \t");
    if (split==line.npos) throw std::invalid_argument("expected an address and a declaration or comment");
    const auto key=line.substr(0,split);
    line=trim(line.substr(split));
    const auto delim=line.find(';');
    const auto note=delim==line.npos ? View{} : trim(line.substr(delim+1));
    line=trim(line.substr(0,delim));
    auto variable=[](View s,bool result=false,bool parameter=false) {
        const auto pos=s.find_last_of(" \t*&");
        if (pos==s.npos) throw std::invalid_argument("expected TYPE NAME");
        const auto type=trim(s.substr(0,pos+(s[pos]=='*' || s[pos]=='&'))),name=trim(s.substr(pos+1));
        const auto bits=width(type,parameter);
        if (!identifier(name) || (!bits && !(result && type=="void")))
            throw std::invalid_argument("invalid type or identifier");
        return Variable{std::string(type),std::string(name),bits};
    };
    const auto plus=key.find('+');
    if (plus!=key.npos && plus && !key.starts_with("image+") && identifier(key.substr(0,plus))) {
        auto field=[&] {
            const auto bracket=line.find('[');
            if (bracket==line.npos) return variable(line);
            const auto declaration=trim(line.substr(0,bracket));
            const auto split=declaration.find_last_of(" \t");
            if (split==declaration.npos || !line.ends_with(']'))
                throw std::invalid_argument("expected TYPE NAME[COUNT]");
            const auto type=trim(declaration.substr(0,split)),name=trim(declaration.substr(split+1));
            const auto size=line.substr(bracket+1,line.size()-bracket-2);
            const auto count=std::all_of(size.begin(),size.end(),digit) ? number(size) : std::nullopt;
            const auto bits=width(type);
            if (!bits || type.ends_with('*') || !member_path(name) || !count || !*count)
                throw std::invalid_argument("invalid fixed scalar array declaration");
            return Variable{std::string(type),std::string(name),bits,*count};
        }();
        const auto offset=number(key.substr(plus+1));
        if (!offset || field.bytes()>UINT32_MAX-*offset) throw std::invalid_argument("invalid field offset");
        const auto end=std::uint64_t(*offset)+field.bytes();
        auto &members=records[std::string(key.substr(0,plus))];
        auto next=members.lower_bound(*offset);
        if ((next!=members.end() && next->first<end) ||
            (next!=members.begin() && std::prev(next)->first+std::prev(next)->second.bytes()>*offset))
            throw std::invalid_argument("overlapping fields");
        auto prefix=[](View a,View b) {return a.size()<b.size() && b.starts_with(a) && b[a.size()]=='.';};
        for (const auto &v:members) {
            if (v.second.name==field.name) throw std::invalid_argument("duplicate field name");
            if (prefix(v.second.name,field.name) || prefix(field.name,v.second.name))
                throw std::invalid_argument("conflicting field name");
        }
        members.emplace_hint(next,*offset,std::move(field));
        return;
    }
    const auto address=image.resolve(key);
    if (!address || image.at(*address).empty()) throw std::invalid_argument("unknown or unmapped address");
    auto &item=items[*address];
    if (!note.empty()) {
        if (!item.comment.empty()) throw std::invalid_argument("duplicate address comment");
        item.comment=note;
        commented=true;
    }
    if (line.empty()) {
        if (note.empty()) throw std::invalid_argument("empty declaration");
        return;
    }
    if (!item.label.empty()) throw std::invalid_argument("duplicate address name");
    View name=line;
    if (const auto open=line.find('(');open!=line.npos) {
        if (!line.ends_with(')') || image.at(*address,true).empty())
            throw std::invalid_argument("expected a function declaration at executable bytes");
        item.result=variable(trim(line.substr(0,open)),true);
        name=item.result.name;
        auto args=trim(line.substr(open+1,line.size()-open-2));
        if (args=="void") args={};
        while (!args.empty()) {
            const auto comma=args.find(',');
            auto arg=variable(trim(args.substr(0,comma)),false,true);
            if (std::any_of(item.parameters.begin(),item.parameters.end(),
                             [&](const auto &a){return a.name==arg.name;}))
                throw std::invalid_argument("duplicate parameter name");
            if (item.parameters.size()>=64) throw std::invalid_argument("too many parameters");
            item.parameters.push_back(std::move(arg));
            if (comma==args.npos) break;
            args=trim(args.substr(comma+1));
            if (args.empty()) throw std::invalid_argument("missing parameter");
        }
    }
    if (!identifier(name)) throw std::invalid_argument("invalid name");
    if (auto existing=image.export_rva(name);existing && *existing!=*address)
        throw std::invalid_argument("name conflicts with an image symbol");
    if (!names.emplace(std::string(name),*address).second) throw std::invalid_argument("duplicate name");
    item.label=reserved(name) ? "name:"+std::string(name) : std::string(name);
    item.declaration=line;
}

const Project::Item *Project::find(U32 rva) const {
    const auto it=items.find(rva);
    return it==items.end() ? nullptr : &it->second;
}
bool Project::typed(U32 entry) const {
    const auto *item=find(entry);
    return item && !item->result.type.empty();
}
std::optional<U32> Project::resolve(View name) const {
    if (name.starts_with("name:")) name.remove_prefix(5);
    else if (name.empty() || !alpha(name.front()) || reserved(name)) return {};
    if (auto it=names.find(name);it!=names.end()) return it->second;
    return {};
}
View Project::label(U32 rva) const {
    const auto *item=find(rva);
    return item ? View(item->label) : View{};
}
View Project::comment(U32 rva) const {
    if (!commented) return {};
    const auto *item=find(rva);
    return item ? View(item->comment) : View{};
}
std::string Project::bit_ranges(View record,U32 offset,unsigned bits) const {
    if (record.empty() || bit_fields.empty() || !bits || bits>64) return {};
    const auto type=bit_fields.find(record);
    if (type==bit_fields.end()) return {};
    const auto start=std::uint64_t(offset)*8;
    const auto &fields=type->second;
    std::string names;
    for (auto it=fields.lower_bound(start);it!=fields.end() && it->first<start+bits;++it) {
        const auto first=it->first-start;
        const auto end=first+it->second.width;
        if (end>bits) break;
        if (!names.empty()) names+=", ";
        names+=it->second.name+"["+std::to_string(first);
        if (end>first+1) names+=".."+std::to_string(end-1);
        names+="]";
    }
    return names;
}
View Project::vtable_owner(View record,std::int64_t offset) const {
    if (record.empty() || offset<0 || offset>UINT32_MAX || virtual_tables.empty()) return {};
    const auto type=virtual_tables.find(record);
    if (type==virtual_tables.end()) return {};
    const auto name=type->second.find(static_cast<U32>(offset));
    return name==type->second.end() ? View{} : View(name->second);
}
const Project::Variable *Project::member(View record,U32 offset,unsigned bits,unsigned &within) const {
    within=0;
    if (record.empty() || record=="void" || (!source.empty() && record=="fn") || width(record)) return nullptr;
    const auto ty=records.find(record);
    if (ty==records.end()) return nullptr;
    const auto end=ty->second.upper_bound(offset);
    if (end==ty->second.begin()) return nullptr;
    const auto field=std::prev(end);
    if (field->second.array_count) {
        const auto delta=offset-field->first;
        if (bits!=field->second.bits || delta>=field->second.bytes() || delta%(bits/8)) return nullptr;
        within=delta;
        return &field->second;
    }
    if (offset!=field->first || bits!=field->second.bits) {
        if (!field->second.storage() || bits%8 || bits>field->second.bits ||
            offset-field->first>(field->second.bits-bits)/8) return nullptr;
        within=offset-field->first;
    }
    return &field->second;
}
// Folded instructions retain their own addresses. A note on data, an
// instruction interior or a gap is not evidence about this expression.
void Project::append_comments(NativeLine &line,const FunctionCode &code,U32 anchor,
                              std::uint64_t first,std::uint64_t after) const {
    line.comments_rendered=true;
    if (first>=after || first>UINT32_MAX) return;
    for (auto it=items.lower_bound(static_cast<U32>(first));it!=items.end() && it->first<after;++it) {
        const auto &[ip,item]=*it;
        if (item.comment.empty() || !code.ops.contains(ip)) continue;
        line.text+=" // ";
        if (ip!=anchor) line.text+="+0x"+hex_rva(ip)+" ";
        line.text+=item.comment;
    }
}

void Project::annotate(NativeAnswer &answer,std::optional<U32> subject) const {
    if (answer.lines.empty()) return;
    const auto *item=find(subject.value_or(answer.lines.front().rva));
    if (!answer.scope.empty()) answer.scope+="; ";
    answer.scope+="project";
    if (item && !item->declaration.empty()) answer.scope+=" "+item->declaration;
    if (!commented) return;
    for (auto &line:answer.lines) {
        if (line.comments_rendered) continue;
        const auto note=comment(line.rva);
        if (!note.empty()) line.text.insert(std::min(line.text.size(),line.text.find('\n'))," // "+std::string(note));
    }
}

// Only the integer evaluator's own small expression grammar is eligible for
// substitution. Never parse strings, instruction text, labels or user notes.
// A member selection needs a known pointer, a constant byte offset and the
// exact load/store width. Keep all unmatched operations and casts intact.
void Project::name_values(U32 entry,const FunctionCode &code,std::span<NativeLine> fields,std::string *leaf) const {
    const auto *fn=find(entry);
    if (!fn || fn->parameters.empty()) return;
    if (leaf && fields.empty() && code.automatic_types.get()==this && !bit_result.empty()) {
        *leaf=bit_result;
        return;
    }
    std::map<std::string,const Variable *,std::less<>> locals;
    struct Atom {
        std::string text;
        const Variable *variable;
        unsigned argument=0;
        bool signed_array=false;
        std::optional<U32> direct_offset{};
    };
    const auto parse=[&](auto &&self,View &s,unsigned depth)->std::optional<Atom> {
        if (depth>8) return {};
        auto token=s.substr(0,s.find_first_not_of("_abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789"));
        if (token.empty()) return {};
        s.remove_prefix(token.size());
        if (token.starts_with("arg")) {
            const auto i=number(token.substr(3));
            if (!i || !*i) return {};
            const auto *v=fn->input(*i-1);
            if (!v) return {};
            return Atom{v->reference() ? "(&"+v->name+")" : v->name,v,*i};
        }
        if (auto it=locals.find(token);it!=locals.end()) return Atom{std::string(token),it->second};
        if (!token.starts_with("mem") || !s.starts_with('[')) return {};
        const auto bits=number(token.substr(3));
        if (!bits) return {};
        s.remove_prefix(1);
        auto base=self(self,s,depth+1);
        if (!base) return {};
        U32 offset=0;
        if (s.starts_with(" + ")) {
            s.remove_prefix(3);
            const auto end=s.find(']');
            const auto delta=number(s.substr(0,end));
            if (!delta || end==s.npos) return {};
            offset=*delta;
            s.remove_prefix(end);
        }
        if (!s.starts_with(']')) return {};
        s.remove_prefix(1);
        unsigned within=0;
        const auto *field=member(base->variable->record(),offset,*bits,within);
        const bool direct=field && base->argument;
        if (!field && base->argument && !code.field_casts.empty()) {
            const auto cast=code.field_casts.find({base->argument,offset,*bits});
            if (cast!=code.field_casts.end() && !cast->second.empty()) {
                field=member(cast->second,offset,*bits,within);
                base->text="(("+cast->second+"*)"+base->text+")";
            }
        }
        if (!field) return {};
        auto prefix=direct && base->variable->reference() ? base->variable->name+"." : std::move(base->text)+"->";
        Atom a{field->access(std::move(prefix)+field->name,*bits,within),field};
        // Only the newly enabled declarations: explicit arrays and debug
        // matrices. Do not reinterpret scalars or existing debug vectors.
        a.signed_array=field->array_count && (source.empty() || field->array_columns) &&
                       (field->type=="i8" || field->type=="i16" || field->type=="i32" || field->type=="i64");
        if (a.signed_array && direct && base->variable->bits==64) a.direct_offset=offset;
        return a;
    };
    auto rewrite=[&](std::string &expression) {
        std::string out;
        View rest=expression;
        if (rest.starts_with("v0 = ")) {
            // The callee can be called arg1 or mem32. Its spelling is not
            // an operand in the synthesized expression.
            auto open=rest.find('(');
            if (open==rest.npos) return;
            out=rest.substr(0,open+1);
            rest.remove_prefix(open+1);
        }
        if (rest.starts_with('v')) {
            const auto split=rest.find(" = ");
            const auto key=rest.substr(0,split);
            const auto idx=number(key.substr(1));
            if (split!=rest.npos && idx && *idx) {
                auto rhs=rest.substr(split+3);
                auto value=parse(parse,rhs,0);
                if (value && !value->signed_array && rhs.empty()) {
                    locals.emplace(std::string(key),value->variable);
                }
            }
        }
        while (!rest.empty()) {
            if (rest.starts_with("&sym:") || rest.starts_with("&export:") || rest.starts_with("&name:")) {
                auto end=rest.find(':')+1;
                while (end<rest.size() && (word(rest[end]) || rest[end]=='.')) ++end;
                out+=rest.substr(0,end);
                rest.remove_prefix(end);
                continue;
            }
            if (!alpha(rest.front())) {
                out+=rest.front();
                rest.remove_prefix(1);
                continue;
            }
            auto tail=rest;
            if (auto a=parse(parse,tail,0)) {
                const bool store=!fields.empty() && rest.size()==expression.size() &&
                    (tail.starts_with(" = ") || tail.starts_with(" += ") || tail.starts_with(" -= ") ||
                     tail.starts_with(" &= ") || tail.starts_with(" |= ") || tail.starts_with(" ^= "));
                if (!a->signed_array || store) {
                    out+=a->text;
                    rest=tail;
                    continue;
                }
                if (a->variable->bits==16 && fields.empty() && leaf && a->direct_offset && !mixed &&
                    std::none_of(fn->parameters.begin(),fn->parameters.end(),[](const auto &p) {
                        return p.name=="u16" || p.name=="i16";
                    }) && word_sum(code,entry,fn->result.bits,*a->direct_offset,a->text)) {
                    out+="u16("+a->text+")";
                    rest=tail;
                    continue;
                }
                // Unknown extension or multiple reads: keep the raw load
                // and let the normal token walk name its base argument.
            }
            auto n=std::size_t{1};
            while (n<rest.size() && word(rest[n])) ++n;
            // Only a cast of one exactly matching unsigned atom is redundant.
            // Keep modular casts around arithmetic and explicit sign changes.
            const auto cast=rest.substr(0,n);
            if ((rest.front()=='u' || rest.front()=='i') && n<rest.size() && rest[n]=='(') {
                auto inner=rest.substr(n+1);
                if (auto a=parse(parse,inner,0);a && inner.starts_with(')')) {
                    // An outer u64 is not a u32 reinterpretation of a
                    // signed dword. Preserve only an exact atom-width cast.
                    if (a->signed_array && cast.substr(1)==View(a->variable->type).substr(1)) {
                        out+=rest.substr(0,n+1);
                        out+=a->text+")";
                        rest=inner.substr(1);
                        continue;
                    }
                    if (rest.front()=='u' && a->variable->type==cast) {
                        out+=a->text;
                        rest=inner.substr(1);
                        continue;
                    }
                }
            }
            out+=rest.substr(0,n);
            rest.remove_prefix(n);
        }
        expression=std::move(out);
    };
    for (auto &row:fields) rewrite(row.text);
    if (leaf && fields.empty()) rewrite(*leaf);
}
} // namespace dfa::native
