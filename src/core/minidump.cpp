#include "dfa/minidump.hpp"
#include "dfa/utf8.hpp"
#include <algorithm>
#include <charconv>
#include <cstring>
#include <stdexcept>

namespace dfa {
namespace {
using U16 = std::uint16_t;
using U32 = std::uint32_t;
using U64 = std::uint64_t;
using Bytes = std::span<const std::uint8_t>;

Bytes slice(Bytes data, U64 offset, U64 count) {
    if (offset > data.size() || count > data.size()-offset)
        throw std::runtime_error("truncated minidump record");
    return data.subspan(static_cast<std::size_t>(offset), static_cast<std::size_t>(count));
}

template<class T = U32> T field(Bytes data, std::size_t offset) {
    T value;
    std::memcpy(&value, slice(data, offset, sizeof(value)).data(), sizeof(value));
    return value;
}

struct Streams {
    Bytes modules, memory, memory64;
    explicit Streams(Bytes data) {
        if (!minidump_file(data) || data.size()<32 || field<U16>(data,4)!=0xa793)
            throw std::runtime_error("invalid Windows minidump header");
        const auto n=field(data,8);
        if (n>65536) throw std::runtime_error("too many minidump streams");
        const auto directory=slice(data,field(data,12),12ull*n);
        for (std::size_t i=0;i<directory.size();i+=12) {
            const auto kind=field(directory,i);
            auto *dest=kind==4 ? &modules : kind==5 ? &memory : kind==9 ? &memory64 : nullptr;
            if (!dest) continue;
            if (dest->data()) throw std::runtime_error("duplicate minidump stream");
            *dest=slice(data,field(directory,i+8),field(directory,i+4));
        }
        if (modules.empty()) throw std::runtime_error("minidump has no module list");
    }
};

std::string basename(Bytes data,U32 at) {
    const auto n=field(data,at);
    if ((n&1) || n>65536) throw std::runtime_error("invalid minidump module name");
    const auto name=slice(data,U64(at)+4,n);
    std::size_t start=n;
    while (start) {
        const auto c=field<U16>(name,start-2);
        if (c=='/' || c=='\\') break;
        start-=2;
    }
    if (n-start>2048) throw std::runtime_error("minidump module name too long");
    std::string out;
    for (std::size_t i=start;i<n;i+=2) {
        U32 cp=field<U16>(name,i);
        if (cp>=0xd800 && cp<=0xdbff && i+2<n) {
            const auto lo=field<U16>(name,i+2);
            if (lo>=0xdc00 && lo<=0xdfff) {
                cp=0x10000+((cp-0xd800)<<10)+(lo-0xdc00);
                i+=2;
            }
        }
        if (cp<32 || cp==127 || (cp>=0xd800 && cp<=0xdfff))
            throw std::runtime_error("invalid minidump module name");
        append_utf8_cp(out,cp);
    }
    return out;
}

constexpr U32 stride=108; // MINIDUMP_MODULE uses four-byte packing.
U32 module_count(Bytes list) {
    const auto count=field(list,0);
    if (!count || count>65536 || count>(list.size()-4)/stride)
        throw std::runtime_error("invalid minidump module count");
    return count;
}

DumpModule module_record(Bytes item,U32 total,U32 index,std::string name) {
    DumpModule module;
    module.name=std::move(name);
    module.index=index;
    module.total=total;
    module.base=field<U64>(item,0);
    module.size=field(item,8);
    if (!module.size || module.base>UINT64_MAX-module.size)
        throw std::runtime_error("invalid minidump module extent");
    return module;
}

DumpModule select_module(Bytes data,Bytes list,std::string_view selector) {
    DumpModule result;
    const auto count=module_count(list);
    const bool by_base=selector.starts_with("0x") || selector.starts_with("0X");
    const bool by_va=selector.starts_with("va:");
    U64 value=0;
    if (by_base || by_va) {
        auto number=by_va ? selector.substr(3) : selector;
        const bool decimal=number.starts_with("dec:");
        if (decimal) number.remove_prefix(4);
        else if (number.starts_with("0x") || number.starts_with("0X")) number.remove_prefix(2);
        const auto *end=number.data()+number.size();
        auto [pos,ec]=std::from_chars(number.data(),end,value,decimal ? 10 : 16);
        if (ec!=std::errc{} || pos!=end)
            throw std::runtime_error("expected --module=NAME, --module=0xBASE or --module=va:ADDRESS");
    }
    const auto lower=[](char c){ return c>='A' && c<='Z' ? c+32 : c; };
    for (U32 i=0;i<count;++i) {
        const auto item=list.subspan(4+stride*i,stride);
        const auto addr=field<U64>(item,0);
        if (by_base && addr!=value) continue;
        if (by_va && (value<addr || value-addr>=field(item,8))) continue;
        const auto at=field(item,20);
        auto name=at ? basename(data,at) : std::string{};
        if (!selector.empty() && !by_base && !by_va &&
            (name.empty() || !std::ranges::equal(selector,name,{},lower,lower))) continue;
        if (result.size) throw std::runtime_error("ambiguous minidump module, select by --module=0xBASE");
        result=module_record(item,count,i,std::move(name));
        if (selector.empty()) break;
    }
    if (!result.size) throw std::runtime_error(by_va ? "VA outside recorded minidump modules" :
                                                     "module not found in minidump");
    return result;
}

constexpr std::size_t max_ranges=1u<<20;

void collect_ranges(Bytes data,Bytes list,bool large,const DumpModule &module,std::vector<DumpRange> &ranges) {
    if (list.empty()) return;
    const auto count=large ? field<U64>(list,0) : field(list,0);
    U64 file=large ? field<U64>(list,8) : 0;
    list=list.subspan(large ? 16 : 4);
    if (count>list.size()/16) throw std::runtime_error("truncated minidump memory list");
    const auto end=module.base+module.size;
    for (U64 i=0;i<count;++i,list=list.subspan(16)) {
        const auto address=field<U64>(list,0);
        const auto size=large ? field<U64>(list,8) : field(list,8);
        if (!large) file=field(list,12);
        if (size>UINT64_MAX-address || size>UINT64_MAX-file)
            throw std::runtime_error("invalid minidump range");
        const auto lo=std::max(address,module.base),hi=std::min(address+size,end);
        if (lo<hi) {
            const auto offset=file+(lo-address);
            slice(data,offset,hi-lo);
            if (ranges.size()>=max_ranges) throw std::runtime_error("too many ranges in one module");
            ranges.push_back({static_cast<U32>(lo-module.base),static_cast<U32>(hi-lo),offset});
        }
        file+=size;
    }
    // Keep the per-stream overlap checks even when the other stream
    // covers the same address. A malformed list is not an empty list.
    std::ranges::sort(ranges,{},&DumpRange::rva);
    std::size_t written=0;
    for (auto range:ranges) {
        if (written) {
            auto &prev=ranges[written-1];
            const auto delta=range.rva-prev.rva;
            if (delta<=prev.size && range.offset==prev.offset+delta) {
                prev.size=std::max(prev.size,delta+range.size);
                continue;
            }
            if (delta<prev.size) throw std::runtime_error("overlapping minidump memory ranges");
        }
        ranges[written++]=range;
    }
    ranges.resize(written);
}

// A full-memory stream may cover only a few bytes in this module. Walk
// both ordered interval lists, using each MemoryList fragment on either
// side of an overlap. Keep the Memory64 offset for an identical overlap.
// Distinct byte values at the same VA cannot describe a single snapshot.
void supplement(Bytes data,std::vector<DumpRange> &full,std::vector<DumpRange> &fragments) {
    if (fragments.empty()) return;
    if (full.empty()) {
        full.swap(fragments);
        return;
    }
    std::vector<DumpRange> result;
    result.reserve(std::min(max_ranges,full.size()+fragments.size()));
    const auto append=[&](DumpRange item) {
        if (!result.empty()) {
            auto &prev=result.back();
            if (prev.rva+prev.size==item.rva && prev.offset+prev.size==item.offset) {
                prev.size+=item.size;
                return;
            }
        }
        if (result.size()>=max_ranges) throw std::runtime_error("too many ranges in one module");
        result.push_back(item);
    };
    std::size_t i=0;
    for (auto part:fragments) {
        const auto end=part.rva+part.size;
        auto at=part.rva;
        const auto offset=[&](U32 rva) { return part.offset+(rva-part.rva); };
        while (i<full.size() && full[i].rva<end) {
            const auto &run=full[i];
            const auto next=run.rva+run.size;
            if (next>at) {
                if (at<run.rva) {
                    append({at,run.rva-at,offset(at)});
                    at=run.rva;
                }
                const auto bytes=std::min(end,next)-at;
                const auto first=run.offset+(at-run.rva);
                if (first!=offset(at) && std::memcmp(data.data()+first,data.data()+offset(at),bytes))
                    throw std::runtime_error("conflicting minidump Memory64List and MemoryList bytes");
                at+=bytes;
                if (next>end) break;
            }
            append(run);
            ++i;
        }
        if (at<end) append({at,end-at,offset(at)});
    }
    while (i<full.size()) append(full[i++]);
    full.swap(result);
}

// Adjacent RVAs stored in disjoint physical runs can still form an
// instruction or a string. Never allocate the virtual image.
void describe_ranges(DumpModule &module) {
    const auto &ranges=module.ranges;
    const auto written=ranges.size();
    U32 end=0;
    for (auto i=written;i;) {
        const auto &range=ranges[--i];
        module.captured+=range.size;
        const auto next=range.rva+range.size;
        if (i+1==written || next!=ranges[i+1].rva) {
            end=next;
            continue;
        }
        if (module.continued_to.empty()) module.continued_to.resize(written);
        module.continued_to[i]=end;
    }
}
} // namespace

std::string_view dump_query_selector(Bytes data,std::string_view module,std::string_view location) {
    if (!module.empty() || location.empty() || !minidump_file(data)) return module;
    if (location.starts_with("call:")) location.remove_prefix(5);
    else if (location.starts_with("caller:")) location.remove_prefix(7);
    if (!location.starts_with("va:")) return {};
    // Ignore a range endpoint, caller ordinal and any operand selector.
    return location.substr(0,location.find_first_of(".,["));
}

DumpModulePage dump_module_page(Bytes data,U32 skip,U32 limit) {
    const auto list=Streams(data).modules;
    DumpModulePage page;
    page.total=module_count(list);
    if (skip>=page.total) return page;
    const auto count=std::min(page.total-skip,limit);
    page.entries.reserve(count);
    for (auto i=skip;i<skip+count;++i) {
        const auto item=list.subspan(4+stride*i,stride);
        const auto at=field(item,20);
        page.entries.push_back(module_record(item,page.total,i,at ? basename(data,at) : std::string{}));
    }
    return page;
}

DumpModule read_dump_module(Bytes data,std::string_view selector) {
    const Streams streams(data);
    auto result=select_module(data,streams.modules,selector);
    std::vector<DumpRange> fragments;
    collect_ranges(data,streams.memory64,true,result,result.ranges);
    collect_ranges(data,streams.memory,false,result,fragments);
    supplement(data,result.ranges,fragments);
    describe_ranges(result);
    return result;
}

PeInfo read_dump_layout(Bytes data,const DumpModule &module,PeDirectoryInfo *imports,PeXrefDirectories *xref) {
    const auto &ranges=module.ranges;
    const auto unavailable=[&](std::string error) {
        // ModuleListStream is enough to translate explicit byte addresses
        // even when no headers exist to identify an instruction set.
        PeInfo result;
        result.image_base=module.base;
        result.image_size=module.size;
        result.error=std::move(error);
        return result;
    };
    if (ranges.empty() || ranges.front().rva) return unavailable("PE headers not captured for selected module");
    auto header=slice(data,ranges.front().offset,ranges.front().size);
    std::vector<std::uint8_t> joined;
    auto pe=read_pe_layout(header,imports,xref);
    if (!pe.valid && ranges.size()>1 && header.size()<(4u<<20)) {
        // A MemoryListStream can store the header pages out of order.
        std::size_t length=header.size();
        for (std::size_t i=1;i<ranges.size() && ranges[i].rva==length;++i) {
            length+=std::min<std::size_t>(ranges[i].size,(4u<<20)-length);
            if (length==(4u<<20)) break;
        }
        if (length>header.size()) {
            joined.resize(length);
            for (const auto &part:ranges) {
                if (part.rva>=length) break;
                const auto n=std::min<std::size_t>(part.size,length-part.rva);
                std::memcpy(joined.data()+part.rva,slice(data,part.offset,n).data(),n);
            }
            pe=read_pe_layout(joined,imports,xref);
        }
    }
    if (!pe.valid) return unavailable("incomplete minidump PE headers ("+pe.error+")");
    if (pe.image_size!=module.size) throw std::runtime_error("minidump and PE image sizes disagree");
    pe.image_base=module.base;
    pe.overlay_size=pe.overlay_offset=0;
    auto sections=std::move(pe.sections);
    pe.sections.clear();
    std::ranges::sort(sections,{},&PeSection::rva);
    std::size_t index=0;
    U32 prior=0;
    for (std::size_t id=0;id<sections.size();++id) {
        const auto &section=sections[id];
        const auto size=section.virtual_bytes();
        if (!size) continue;
        if (section.rva<prior || section.rva>pe.image_size || size>pe.image_size-section.rva)
            throw std::runtime_error("ambiguous PE section in minidump");
        const auto end=section.rva+size;
        prior=end;
        auto at=section.rva;
        while (at<end) {
            while (index<ranges.size() && ranges[index].rva+ranges[index].size<=at) ++index;
            const auto *range=index<ranges.size() ? &ranges[index] : nullptr;
            const bool present=range && range->rva<=at;
            const auto next=range ? std::min(end,present ? range->rva+range->size : range->rva) : end;
            auto &s=pe.sections.emplace_back(section);
            s.rva=at;
            s.vsize=next-at;
            s.raw_size=present ? s.vsize : 0;
            s.raw_offset=present ? range->offset+(at-range->rva) : 0;
            s.missing_raw_pointer=false;
            s.dump_section=static_cast<U16>(id+1);
            at=next;
        }
    }
    return pe;
}
} // namespace dfa
