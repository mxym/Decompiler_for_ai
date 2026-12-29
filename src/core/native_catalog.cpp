#include "native_catalog.hpp"
#include "native_elf.hpp"
#include "native_function.hpp"
#include "native_pdata.hpp"
#include <algorithm>
#include <cstring>

namespace dfa::native {
namespace {
using U32=std::uint32_t;
using Bytes=std::span<const std::uint8_t>;
template<class T> T item(const std::uint8_t *data) {
    T n;
    std::memcpy(&n,data,sizeof(n));
    return n;
}
std::string_view spelling(Bytes bytes) {
    const auto limit=std::min<std::size_t>(bytes.size(),4096);
    for (std::size_t n=0;n<limit;++n) {
        if (!bytes[n]) return {reinterpret_cast<const char *>(bytes.data()),n};
        if (bytes[n]<32 || bytes[n]>=127) break;
    }
    return {};
}

bool contains(std::string_view name,std::string_view filter) {
    if (filter.empty()) return true;
    if (filter.size()>name.size()) return false;
    const auto lower=[](char c) { return c>='A' && c<='Z' ? char(c|32) : c; };
    return std::search(name.begin(),name.end(),filter.begin(),filter.end(),
        [lower](char a,char b) { return lower(a)==lower(b); })!=name.end();
}

// Only bound display. A selection resolves via the full RVA, even if
// the display abbreviates a long decorated name.
std::string display(std::string_view raw,bool compact) {
    const auto n=compact ? 96u : 512u;
    std::string text;
    if (raw.size()>n) text=std::string(raw.substr(0,n-27))+"..."+std::string(raw.substr(raw.size()-24));
    else text=raw;
    for (auto &c:text) if (static_cast<unsigned char>(c)<32 || static_cast<unsigned char>(c)>126) c='?';
    return text;
}
} // namespace

void Catalog::read_exports() {
    const auto dir=image.xref_dirs.exports;
    if (!dir.present) return;
    const auto h=image.at(dir.rva);
    if (dir.size<40 || h.size()<40) { partial=true;return; }
    const auto field=[&](int offset) { return item<U32>(h.data()+offset); };
    const auto base=field(16),count=field(20),named=field(24);
    const auto targets=image.at(field(28)),labels=image.at(field(32)),ordinals=image.at(field(36));
    if (!field(28) || count>targets.size()/4 || count>(1u<<21) || named>(1u<<21) ||
        (named && (!field(32) || !field(36))) || named>labels.size()/4 || named>ordinals.size()/2) {
        partial=true;
        return;
    }
    std::vector<bool> present(count);
    auto add=[&](U32 index,std::string_view name) {
        const auto at=item<U32>(targets.data()+4ull*index);
        if (!at && name.empty()) return; // Hole in the address table.
        if (!at || at>=image.pe.image_size || index>UINT32_MAX-base) {partial=true;return;}
        const auto kind=at>=dir.rva && at-dir.rva<dir.size ? Forward : Export;
        if (kind==Forward && spelling(image.at(at)).empty()) {partial=true;return;}
        names.push_back({at,kind,name,base+index});
        if (kind==Export && !image.at(at,true).empty()) seeds.push_back(at);
    };
    for (U32 i=0;i<named;++i) {
        const U32 index=item<std::uint16_t>(ordinals.data()+2ull*i);
        const auto ptr=item<U32>(labels.data()+4ull*i);
        const auto name=ptr ? spelling(image.at(ptr)) : std::string_view{};
        if (index>=count || name.empty()) {partial=true;continue;}
        add(index,name);
        present[index]=true;
    }
    for (U32 i=0;i<count;++i) if (!present[i]) add(i,{});
}

void Catalog::read_names() {
    if (have_names) return;
    if (image.has_entry() && !image.at(image.pe.entry_rva,true).empty()) seeds.push_back(image.pe.entry_rva);
    if (!image.symbols) read_exports();
    if (const auto symbols=image.symbols ? image.symbols.get() : image.coff.get()) {
        const auto &table=symbols->load(image);
        const auto &starts=table.entries();
        seeds.insert(seeds.end(),starts.begin(),starts.end());
        for (auto [name,at]:table.exported) names.push_back({at,Export,name});
        for (auto [name,at]:table.definitions()) names.push_back({at,Definition,name});
    }
    std::sort(names.begin(),names.end(),[](const auto &a,const auto &b) {
        if (a.at!=b.at) return a.at<b.at;
        if (a.text!=b.text) return a.text<b.text;
        if (a.kind!=b.kind) return a.kind>b.kind;
        return a.ordinal<b.ordinal;
    });
    names.erase(std::unique(names.begin(),names.end(),[](const auto &a,const auto &b) {
        return a.at==b.at && a.text==b.text && (!a.text.empty() || a.ordinal==b.ordinal);
    }),names.end());
    std::sort(seeds.begin(),seeds.end());
    seeds.erase(std::unique(seeds.begin(),seeds.end()),seeds.end());
    have_names=true;
}

void Catalog::read_imports() {
    if (have_slots) return;
    if (image.symbols) {
        for (auto [slot,name]:image.symbols->imported(image)) imports.push_back({slot,Slot,name});
    } else {
        for (const auto &r:image.pe_import_ranges()) {
            for (U32 i=0;i<r.count;++i) {
                if (imports.size()>=1u<<21 || i>(UINT32_MAX-r.first)/8) { incomplete_slots=true;break; }
                imports.push_back({r.first+8*i,Slot,{}});
            }
        }
    }
    have_slots=true;
}

// A large .pdata or .eh_frame_hdr stays in the mapping. Merge the
// sorted stream with known symbols, aliases and header entries. Never
// materialize a second array containing every anonymous function.
template<class Visit> void Catalog::entries(U32 first,bool &incomplete,Visit &&visit) {
    auto label=std::lower_bound(seeds.begin(),seeds.end(),first);
    const auto up_to=[&](U32 bound) {
        while (label!=seeds.end() && *label<bound) {
            const auto at=*label++;
            if (!image.at(at,true).empty() && !visit(at)) return false;
        }
        return true;
    };
    const auto entry=[&](U32 at) {
        if (!up_to(at)) return false;
        if (label!=seeds.end() && *label==at) ++label;
        return visit(at);
    };
    if (image.is_elf() && image.symbols->large_frames) {
        if (!enumerate_elf_frames(image,first,entry)) return;
    } else if (!image.symbols && image.pe.exception.present) {
        const RuntimeTable rows(image);
        if (image.pe.exception.size!=rows.size() || rows.size()%12) incomplete=true;
        const auto n=rows.size()/12;
        std::size_t lo=0,hi=first ? n : 0;
        while (lo<hi) {
            const auto mid=lo+(hi-lo)/2;
            if (item<U32>(rows.row(mid))<first) lo=mid+1;
            else hi=mid;
        }
        U32 previous=0;
        for (auto i=lo;i<n;++i) {
            const auto row=rows.row(i);
            const auto at=item<U32>(row),end=item<U32>(row+4);
            if (!at && !end) continue;
            if (at<first || at<=previous || end<=at || end>image.pe.image_size ||
                image.at(at,true).empty()) {incomplete=true;continue;}
            previous=at;
            // Follow chaining before advertising a cold piece as a
            // function. The owner's own .pdata row supplies its entry.
            const auto owner=image.runtime_piece(at);
            if (!owner) {incomplete=true;continue;}
            if (owner->entry==at && !entry(at)) return;
        }
    }
    (void)up_to(UINT32_MAX);
}

namespace {
// FF /4 is only a negative prefilter. A candidate still has to be
// reachable from an entry and pass the normal switch proof.
bool might_dispatch(Bytes block) {
    while (block.size()>=2) {
        const auto *head=static_cast<const std::uint8_t *>(std::memchr(block.data(),0xff,block.size()-1));
        if (!head) return false;
        if ((head[1]&0x38)==0x20) return true;
        block=block.subspan(head-block.data()+1);
    }
    return false;
}

std::map<U32,std::string> describe_switches(const FlowListing &code) {
    std::map<U32,std::string> rows;
    for (const auto &[ip,t]:code.switches) {
        if (t.targets.empty()) continue;
        auto &text=rows[ip];
        text=t.prefix ? "known prefix " : t.possible() ? "possible " : "switch ";
        text+=t.selector+"[0.."+std::to_string(t.targets.size()-1)+"]";
        if (t.otherwise) text+=" default +0x"+hex_rva(*t.otherwise);
    }
    for (const auto &[ip,t]:code.byte_tables)
        rows.try_emplace(ip,t.abi ? "byte dispatch [0..255] (Win64 ABI)" : "byte dispatch [0..255]");
    for (const auto &[ip,t]:code.conditional_tables) {
        // Match the [*] view. An exact set of selected slots (often
        // tail destinations) is independent of a conditional preview.
        if (t.preview.count)
            rows.try_emplace(ip,"conditional table, "+std::to_string(t.preview.count)+" known slots");
        else if (!t.selected.empty())
            rows.try_emplace(ip,"known indices, "+std::to_string(t.selected.size())+" slots");
    }
    return rows;
}
} // namespace

std::optional<NativeAnswer> entry_table_page(FlowSession &flow,FlowRange range,unsigned limit,unsigned skip) {
    const auto *code=flow.body_listing(range,true);
    if (!code) return {};
    auto sites=describe_switches(*code);
    // Descriptor and vptr mappings use hexadecimal keys. Keep them in
    // the existing conditional-target view, not a decimal slot list.
    for (const auto &[ip,t]:code->conditional_tables)
        if (!t.preview.mappings.rows.empty() && !code->switches.contains(ip) &&
            !code->byte_tables.contains(ip)) sites.erase(ip);
    if (sites.empty()) return {};
    // A table at the entry itself remains directly addressable. An
    // alias for a setup instruction must not hide other sites.
    if (sites.contains(range.start)) return flow.table_cases(range,range.start,limit,skip);
    const bool partial=!code->partial.empty() || code->resume || code->overlapping;
    // Multiple opcode handlers can share one immutable indexed array.
    // Keep all physical sites in 'switches', while the entry projection
    // needs just one set of slots. Different bounds or any unresolved
    // path keep the independent site rows.
    const auto common=[&] {
        if (partial || sites.size()!=code->switches.size()) return false;
        const auto &first=code->switches.begin()->second;
        if (!first.pointer_slots) return false;
        for (const auto &[ip,t]:code->switches)
            if (t.possible() || t.prefix || t.otherwise || t.pointer_base!=first.pointer_base ||
                t.pointer_slots!=first.pointer_slots || t.targets!=first.targets) return false;
        return true;
    };
    if (sites.size()==1 || common()) {
        const auto jump=sites.begin()->first;
        auto page=flow.table_cases(range,jump,limit,skip);
        if (page) {
            page->scope+=" at +0x"+hex_rva(jump);
            if (sites.size()>1) page->scope+="; "+std::to_string(sites.size())+" sites";
            if (partial) page->scope+="; partial function coverage";
        }
        return page;
    }
    NativeAnswer answer;
    answer.scope=partial ? "dispatch sites; partial function coverage" : "dispatch sites";
    answer.dispatch_directory=true;
    for (auto &[ip,label]:sites) {
        if (skip) { --skip; continue; }
        if (answer.lines.size()==limit) { answer.limited=true; break; }
        answer.lines.push_back({ip,std::move(label)});
    }
    return answer;
}

NativeAnswer Catalog::sites(FlowSession &flow,const NativeRequest &request) {
    NativeAnswer result;
    auto text=request.location=="*" ? std::string_view{} : request.location;
    const bool scan=text.empty() || text.starts_with("scan:");
    U32 first=0,from=0;
    bool incomplete=false;
    if (scan && !text.empty()) {
        text.remove_prefix(5);
        // Resume in a fresh session too. A complete suffix cannot close
        // an unresolved dispatch or damaged entry in an earlier page.
        if (text.ends_with(":p")) {
            incomplete=true;
            text.remove_suffix(2);
        }
        const auto split=text.find(':');
        const auto start=Image::number(text.substr(0,split));
        const auto next=split==text.npos ? std::optional<std::uint64_t>{0} : Image::number(text.substr(split+1));
        if (!start || !next || *start>UINT32_MAX || *next>UINT32_MAX) {
            result.error="invalid switches cursor";
            return result;
        }
        first=static_cast<U32>(*start);
        from=static_cast<U32>(*next);
    }
    auto skip=request.skip;
    std::size_t examined=0,steps=0,functions=0;
    result.scope=scan ? "switches in known functions" : "switches";
    const auto pause=[&](U32 entry,U32 site=0) {
        result.limited=true;
        result.next_address="scan:0x"+hex_rva(entry);
        if (site) result.next_address+=":0x"+hex_rva(site);
        if (incomplete) result.next_address+=":p";
        return false;
    };
    const auto function=[&](U32 at) {
        const auto home=image.function_home(at);
        const FlowRange range=home ? FlowRange{home->first,home->second} : FlowRange{at,{}};
        if (scan) {
            // A continuation carries both the entry and the physical
            // site. A page can stop in a sparse region or in one large
            // routine without repeating accepted cases on the next page.
            if (!skip && (examined>=32u<<20 || steps>=131072 || functions>=32768)) return pause(at);
            ++functions;
            if (range.end && *range.end>range.start) {
                const auto n=*range.end-range.start;
                const auto data=image.at(range.start,true);
                if (n<=data.size() && image.contiguous_code(range.start,n)) {
                    examined+=n;
                    if (!might_dispatch(data.first(n))) return true;
                }
            }
        }
        const auto *code=flow.body_listing(range,true);
        if (!code) return true;
        steps+=code->ops.size();
        if (!code->partial.empty() || code->resume || code->overlapping) incomplete=true;
        for (auto &[ip,description]:describe_switches(*code)) {
            if (at==first && ip<from) continue;
            if (skip) {--skip;continue;}
            if (result.lines.size()==request.limit) {
                if (scan) return pause(at,ip);
                result.limited=true;
                return false;
            }
            if (scan) description+=" in +0x"+hex_rva(range.start);
            result.lines.push_back({ip,std::move(description)});
        }
        return true;
    };
    if (scan) {
        read_names();
        incomplete|=partial;
        entries(first,incomplete,function);
    } else if (const auto at=image.resolve(text);at && !image.at(*at,true).empty()) {
        function(*at);
    } else result.error="expected executable function address or symbol";
    if (incomplete) result.scope+="; partial";
    return result;
}

NativeAnswer Catalog::page(std::optional<FlowSession> &flow,GpuMode gpu,const NativeRequest &request) {
    if (request.mode==NativeMode::Switches) {
        if (!flow) flow.emplace(image,gpu);
        return sites(*flow,request);
    }
    read_names();
    NativeAnswer result;
    const auto filter=request.location=="*" ? std::string_view{} : request.location;
    auto skip=request.skip;
    bool incomplete=partial;
    const auto append=[&](U32 at,std::string text) {
        if (skip) {--skip;return true;}
        if (result.lines.size()==request.limit) {
            result.limited=true;
            return false;
        }
        result.lines.push_back({at,std::move(text)});
        return true;
    };
    const auto show=[&](const Name &row) {
        auto name=row.text;
        std::string storage;
        if (row.kind==Slot && name.empty()) {
            storage=image.import_slot_name(row.at);
            if (storage.empty()) {incomplete=true;return true;}
            name=storage;
        } else if (name.empty()) {
            storage="#"+std::to_string(row.ordinal);
            name=storage;
        }
        if (!contains(name,filter)) return true;
        auto label=display(name,request.terse_blocks);
        if (row.kind==Forward) label+=" -> "+display(spelling(image.at(row.at)),request.terse_blocks);
        if (row.kind==Slot && image.symbols) label=(image.is_elf() ? "got:" : "slot:")+label;
        return append(row.at,std::move(label));
    };
    if (request.mode==NativeMode::Functions) {
        result.scope="known function entries";
        auto pos=names.begin();
        entries(0,incomplete,[&](U32 at) {
            while (pos!=names.end() && pos->at<at) ++pos;
            // Prefer the first matching spelling. Only one function row
            // per address, even when an export has several aliases.
            if (image.project) {
                const auto label=image.project->label(at);
                if (!label.empty() && contains(label,filter))
                    return append(at,display(label,request.terse_blocks));
            }
            for (auto p=pos;p!=names.end() && p->at==at;++p)
                if (p->kind!=Forward && contains(p->text,filter)) return show(*p);
            if (!filter.empty()) return true;
            if (skip) {--skip;return true;}
            if (image.has_entry() && image.pe.entry_rva==at) return append(at,"entry");
            const auto home=image.function_home(at);
            return append(at,home && home->first==at ? std::to_string(home->second-at)+" B" : "function");
        });
    } else {
        const bool all=request.mode==NativeMode::Symbols;
        result.scope=all ? "symbols" : "exports";
        for (const auto &row:names) if (all || row.kind!=Definition)
            if (!show(row)) break;
        if (all && !result.limited) {
            read_imports();
            incomplete|=incomplete_slots;
            for (const auto &row:imports) if (!show(row)) break;
        }
    }
    if (incomplete) result.scope+="; partial metadata";
    return result;
}
} // namespace dfa::native
