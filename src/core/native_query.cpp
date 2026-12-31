#include "dfa/native_query.hpp"
#include "native_apx.hpp"
#include "cfg/candidate_arms.hpp"
#include "discovery/catalog_discovery.hpp"
#include "ir/program_slice.hpp"
#include "discovery/layout_evidence.hpp"
#include "native_cache.hpp"
#include "native_catalog.hpp"
#include "lifecycle_roots.hpp"
#include "native_decode.hpp"
#include "native_decompile.hpp"
#include "native_dispatch_targets.hpp"
#include "native_exception.hpp"
#include "native_elf.hpp"
#include "native_function.hpp"
#include "native_function_cfg.hpp"
#include "native_flow.hpp"
#include "search_blocks.hpp"
#include "search_captured.hpp"
#include "session_search.hpp"
#include "session_captured.hpp"
#include "search_selection.hpp"
#include "native_local.hpp"
#include "native_refs.hpp"
#include "native_resume.hpp"
#include "native_sources.hpp"
#include "native_unwind.hpp"
#include "native_xref_decode.hpp"
#include "dfa/mapped_file.hpp"
#include <algorithm>
#include <charconv>
#include <cstring>
#include <list>
#include <unordered_map>
extern "C" {
#include "Zydis.h"
}
#include <array>

namespace dfa {
namespace {
std::string unmapped_section(const PeSection &s,std::uint32_t rva);
}

namespace search_detail {
SearchSelection search_selection(const native::Image &image,std::string_view where) {
    SearchSelection result;
    auto &ranges=result.ranges;
    const auto fail=[&](std::string error="expected an unambiguous section or valid hex file range START..END") {
        return SearchSelection{{},std::move(error)};
    };
    if (where.empty()) {
        if (image.dump) {
            if (image.dump->ranges.empty()) return fail("no bytes captured for selected module");
            for (const auto &r:image.dump->ranges) {
                ranges.emplace_back(r.offset,r.size);
                result.rvas.push_back(r.rva);
            }
            result.partial=image.dump->captured<image.dump->size;
        } else ranges.emplace_back(0,image.bytes.size());
    } else if (const auto split=where.find("..");split!=where.npos) {
        const auto parse=[](std::string_view s,std::size_t &n) {
            if (s.starts_with("0x") || s.starts_with("0X")) s.remove_prefix(2);
            const auto r=std::from_chars(s.data(),s.data()+s.size(),n,16);
            return r.ec==std::errc{} && r.ptr==s.data()+s.size();
        };
        std::size_t lo,hi;
        if (!parse(where.substr(0,split),lo) || !parse(where.substr(split+2),hi) ||
            lo>hi || hi>image.bytes.size()) return fail();
        ranges.emplace_back(lo,hi-lo);
    } else {
        const PeSection *first=nullptr;
        for (const auto &s:image.pe.sections) {
            if (s.name!=where) continue;
            if (first && (!s.dump_section || first->dump_section!=s.dump_section)) return fail();
            if (!first) first=&s;
            const auto n=s.file_bytes(image.bytes.size());
            if (n || !s.virtual_bytes()) {
                ranges.emplace_back(std::min<std::uint64_t>(s.raw_offset,image.bytes.size()),n);
                if (image.dump) result.rvas.push_back(s.rva);
            }
            if (n<s.virtual_bytes()) result.partial=true;
        }
        if (image.symbols) for (const auto &s:image.symbols->sections) {
            if (s.name!=where) continue;
            const auto bytes=image.at(s.rva);
            if (first || !ranges.empty() || !s.size || bytes.size()<s.size) return fail();
            ranges.emplace_back(static_cast<std::size_t>(bytes.data()-image.bytes.data()),s.size);
        }
        if (ranges.empty()) return first ? fail(unmapped_section(*first,first->rva)) : fail();
    }
    if (!result.rvas.empty()) {
        bool fragmented=false;
        for (std::size_t i=1;i<ranges.size();++i)
            fragmented|=result.rvas[i-1]+ranges[i-1].second==result.rvas[i];
        // Keep small sets of isolated, ordered ranges on the file cache.
        // For many short records, prepare one pair of patterns per query.
        const bool ordered=std::ranges::is_sorted(ranges);
        if (!fragmented && ordered) {
            if (ranges.size()<=64 || std::ranges::count_if(ranges,[](auto r){return r.second<=(1u<<20);})<=64)
                result.rvas.clear();
            else result.ordered_runs=true;
        }
        if (ranges.size()>1) {
            std::vector<SearchSelection::Range> sorted;
            if (!ordered) {
                sorted=ranges;
                std::ranges::sort(sorted);
            }
            const auto &ordered=sorted.empty() ? ranges : sorted;
            for (std::size_t i=1;i<ordered.size();++i)
                if (ordered[i-1].first+ordered[i-1].second>ordered[i].first)
                    return fail("overlapping memory records in minidump");
            // Whole-module offsets are now known to be unique. A section
            // can still alias records in another section of MemoryListStream.
            // Check this once instead of searching every record at every hit.
            if (!result.rvas.empty()) {
                result.unique_offsets=true;
                if (!where.empty()) for (const auto &s:image.pe.sections) {
                    if (!s.raw_size || s.name==where) continue;
                    const auto r=std::partition_point(ordered.begin(),ordered.end(),
                        [&](auto range){return range.first+range.second<=s.raw_offset;});
                    if (r!=ordered.end() && r->first<s.raw_offset+s.raw_size) {
                        result.unique_offsets=false;
                        break;
                    }
                }
            }
        }
    }
    return result;
}

std::size_t SearchSelection::offset(std::size_t rva) const {
    const auto index=std::size_t(std::ranges::upper_bound(rvas,rva)-rvas.begin())-1;
    return ranges[index].first+(rva-rvas[index]);
}

// Compare in virtual order, but return the physical offset of each start.
// Only copy a window when it would straddle disjoint file records. A hole
// ends the window even if the two records touch on disk.
bool CapturedWindow::read(const SearchSelection &view,std::span<const std::uint8_t> data,std::size_t ahead,
                          std::size_t step) {
    if (index==view.ranges.size()) return false;
    base=view.rvas[index]+skip;
    const auto [offset,size]=view.ranges[index];
    auto first=data.subspan(offset+skip,size-skip);
    auto adjacent=[&](std::size_t i) {
        return i+1<view.ranges.size() && view.rvas[i]+view.ranges[i].second==view.rvas[i+1];
    };
    if (!adjacent(index) || (first.size()>=step && first.size()-step>=ahead)) {
        bytes=first;
        starts=std::min(first.size(),step);
    } else {
        buffer.assign(first.begin(),first.end());
        const auto budget=step+std::min(ahead,SIZE_MAX-step);
        for (auto i=index;buffer.size()<budget && adjacent(i);++i) {
            const auto [off,n]=view.ranges[i+1];
            const auto part=data.subspan(off,std::min(n,budget-buffer.size()));
            buffer.insert(buffer.end(),part.begin(),part.end());
        }
        bytes=buffer;
        starts=std::min(bytes.size(),step);
    }
    advance(view,starts);
    return true;
}
} // namespace search_detail

namespace {
constexpr char hex_digits[] = "0123456789abcdef";
std::string byte_directive(std::uint8_t byte) {
    std::string line = "db 0x00";
    line[5] = hex_digits[byte >> 4];
    line[6] = hex_digits[byte & 15];
    return line;
}

void assembly_span(const native::Image &image, std::span<const std::uint8_t> bytes, std::uint32_t start,
                   std::uint32_t limit, bool linear, NativeAnswer &answer, std::uint32_t logical_end=0) {
    const auto &config = native::intel_decoder();
    // Reuse the already formatted row only within this contiguous span.
    // A prefix picks a slot, but the complete instruction must match. Never
    // reuse a PC-relative operand or a failed decode (including a cut tail).
    struct Prior { std::uint32_t row; unsigned length; };
    std::array<Prior,512> recent;
    if (linear) recent.fill({});
    auto data=bytes.data();
    std::array<std::uint8_t,256> scratch;
    const auto reserve=std::min<std::size_t>(limit,4096);
    if (answer.lines.capacity()<reserve) answer.lines.reserve(reserve);
    std::uint32_t pos = start;
    while ((!bytes.empty() || pos<logical_end) && answer.lines.size() < limit) {
        // At most 15 bytes form an x86 instruction. Finish the tail of a
        // physical record with the next virtual bytes before decoding it.
        // The formatting cache only compares bytes in its current window.
        if (bytes.size()<15 && pos<logical_end && bytes.size()<logical_end-pos) {
            const auto window=image.stream_at(pos,logical_end,scratch);
            if (window.size()<=bytes.size()) {
                answer.error="missing bytes in captured instruction range";
                return;
            }
            bytes=window;
            data=bytes.data();
            start=pos;
            if (linear) recent.fill({});
        }
        Prior *prior=nullptr;
        if (linear && bytes.size()>=4) {
            std::uint32_t prefix;
            std::memcpy(&prefix,bytes.data(),sizeof(prefix));
            prior=&recent[(prefix*0x9e3779b1u)>>23];
            const auto length=prior->length;
            if (length && length<=bytes.size()) {
                const auto &row=answer.lines[prior->row];
                if (std::memcmp(data+(row.rva-start),bytes.data(),length)==0) {
                    answer.lines.push_back({pos,row.text});
                    pos+=length;
                    bytes=bytes.subspan(length);
                    continue;
                }
            }
        }
        ZydisDecodedInstruction instruction;
        ZydisDecodedOperand operands[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!config.read(bytes, instruction, operands)) {
            std::string line;
            const auto apx=native::decode_apx(bytes,image.pe.image_base+pos,&line);
            if (apx.length) {
                answer.lines.push_back({pos,std::move(line)});
                if (!linear && apx.terminal()) return;
                if (apx.length>UINT32_MAX-pos) return;
                pos+=apx.length;
                bytes=bytes.subspan(apx.length);
                continue;
            }
            if (linear) {
                answer.lines.push_back({pos++, byte_directive(bytes.front())});
                bytes = bytes.subspan(1);
                continue;
            }
            if (answer.lines.empty())
                answer.error = "invalid or truncated instruction";
            else
                answer.scope = "partial: invalid or truncated next instruction";
            return;
        }
        std::array<char, 256> text{};
        if (!ZYAN_SUCCESS(ZydisFormatterFormatInstruction(&config.formatter, &instruction, operands,
                                                          instruction.operand_count_visible, text.data(), text.size(),
                                                          image.pe.image_base + pos, nullptr))) {
            if (linear) {
                answer.lines.push_back({pos++, byte_directive(bytes.front())});
                bytes = bytes.subspan(1);
                continue;
            }
            answer.error = "could not format instruction";
            return;
        }
        std::string line(text.data());
        if (instruction.raw.imm[0].is_relative && image.pe.image_base < image.pe.image_size && image.pe.image_base) {
            const auto rva=std::int64_t(pos)+instruction.length+instruction.raw.imm[0].value.s;
            if (rva>=0 && static_cast<std::uint64_t>(rva)<image.pe.image_size-image.pe.image_base) {
                const auto literal=line.rfind("0x");
                if (literal!=std::string::npos) line.insert(literal,"va:");
            }
        }
        if (instruction.operand_count_visible) {
            const auto name=native::import_target(image,pos,instruction,operands[0]);
            if (!name.empty()) line.append(" ; ").append(name);
            else if (!linear && instruction.raw.imm[0].is_relative &&
                     (instruction.mnemonic==ZYDIS_MNEMONIC_CALL || instruction.mnemonic==ZYDIS_MNEMONIC_JMP)) {
                const auto dest=std::int64_t(pos)+instruction.length+instruction.raw.imm[0].value.s;
                if (dest>=0 && dest<image.pe.image_size) {
                    const auto target=static_cast<std::uint32_t>(dest);
                    auto symbol=native::import_thunk_name(image,target);
                    if (symbol.empty() && (image.symbols || image.coff || image.project)) symbol=image.display_name(target);
                    if (!symbol.empty()) line.append(" ; ").append(symbol);
                }
            }
        }
        if (prior && !(instruction.attributes & ZYDIS_ATTRIB_IS_RELATIVE))
            *prior={static_cast<std::uint32_t>(answer.lines.size()),instruction.length};
        answer.lines.push_back({pos, std::move(line)});
        const auto category = instruction.meta.category;
        if (!linear && (category == ZYDIS_CATEGORY_UNCOND_BR || category == ZYDIS_CATEGORY_COND_BR ||
            native::terminal_instruction(instruction,image.pe.subsystem)))
            return;
        if (instruction.length > UINT32_MAX - pos)
            return;
        pos += instruction.length;
        bytes = bytes.subspan(instruction.length);
    }
    answer.limited = !bytes.empty() || pos<logical_end;
    if (answer.limited)
        answer.next_rva = pos;
}

NativeAnswer selection_error(std::string message) {
    NativeAnswer answer;
    answer.error = std::move(message);
    return answer;
}

// An ELF spelling may denote several versions of a function. Reuse the
// sorted name table on lookup failure. Never choose a version for the caller.
std::string ambiguous_entries(const native::Image &image,std::string_view address) {
    if (!image.is_elf()) return {};
    if (address.starts_with("sym:")) address.remove_prefix(4);
    else if (address.starts_with("export:")) address.remove_prefix(7);
    else return {};
    const auto &symbols=image.symbols->load(image);
    const auto matches=symbols.prefix(address);
    if (matches.size()<2 || matches[1].first!=address) return {};
    std::array<std::uint32_t,3> entries;
    std::size_t count=0,checked=0;
    bool more=false;
    for (const auto &[name,rva]:matches) {
        if (name!=address || checked==128) break;
        ++checked;
        const auto range=image.runtime_piece(rva);
        if (!range || range->entry!=rva || image.at(rva,true).empty()) continue;
        if (count==entries.size()) { more=true; break; }
        entries[count++]=rva;
    }
    if (count<2) return {};
    std::string error="ambiguous ELF symbol (";
    for (std::size_t i=0;i<count;++i) {
        if (i) error+=", ";
        error+="rva:"+native::hex_rva(entries[i]);
    }
    if (more) error+=", ...";
    else if (symbols.limited() || (checked<matches.size() && matches[checked].first==address))
        error+=", partial";
    return error+")";
}

// A virtual address may be a valid reference target without having any
// bytes to decode. Only byte consumers need this diagnostic.
std::string unmapped_section(const PeSection &s,std::uint32_t rva) {
    if (s.dump_section) return "+0x"+native::hex_rva(rva)+" "+pe_section_label(s)+" not captured";
    return "+0x" + native::hex_rva(rva) + " " + pe_section_label(s) +
        " has no file-backed bytes (" + std::string(s.missing_reason(rva-s.rva)) + ")";
}

std::string missing_bytes(const native::Image &image,std::uint32_t rva) {
    if (image.symbols || rva>=image.pe.image_size) return {};
    if (image.dump) {
        const auto *s=image.dump_section_at(rva,1);
        return s && !s->raw_size ? unmapped_section(*s,rva) : std::string{};
    }
    for (const auto &s:image.pe.sections) {
        if (rva<s.rva || rva-s.rva>=s.virtual_bytes()) continue;
        if (rva-s.rva>=s.file_bytes(image.bytes.size())) return unmapped_section(s,rva);
    }
    return {};
}

// A secondary selector (--from or one failed item of a function batch)
// can name a valid RVA in a section with no available bytes.
std::string code_address_issue(const native::Image &image,std::string_view address,std::optional<std::uint32_t> at) {
    if (address=="entry" && !image.has_entry()) return "image header declares no entry point";
    if (!at) return ambiguous_entries(image,address);
    if (image.at(*at).empty()) return missing_bytes(image,*at);
    return {};
}

NativeAnswer address_error(const native::Image &image,std::string_view address,std::string_view fallback,
                           std::optional<std::uint32_t> at={}) {
    auto message=code_address_issue(image,address,at);
    if (message.empty()) message=fallback;
    return selection_error(std::move(message));
}

// Only attribute a failed decode to a gap if the decoder needed more
// bytes and that next byte is actually missing within the selected range.
void check_truncated_entry(const native::Image &image,native::FlowRange range,NativeAnswer &result) {
    if (image.symbols || result.error==native::no_call_row) return;
    const auto bytes=image.at(range.start,true);
    if (bytes.empty() || bytes.size()>=ZYDIS_MAX_INSTRUCTION_LENGTH) return;
    const auto next=range.start+static_cast<std::uint32_t>(bytes.size());
    if ((range.end && next>=*range.end) || !image.at(next).empty()) return;
    ZydisDecodedInstruction ins;
    if (ZydisDecoderDecodeInstruction(&native::intel_decoder().decoder,nullptr,bytes.data(),bytes.size(),&ins)!=
        ZYDIS_STATUS_NO_MORE_DATA) return;
    if (const auto gap=missing_bytes(image,next);!gap.empty())
        result.error="truncated instruction at +0x"+native::hex_rva(range.start)+", "+gap;
}

bool unique_mapping(const native::Image &image, std::uint32_t start, std::uint64_t end) {
    return std::count_if(image.pe.sections.begin(), image.pe.sections.end(), [&](const auto &s) {
        return s.rva < end && std::uint64_t(s.rva) + (s.vsize ? s.vsize : s.raw_size) > start;
    }) == 1;
}

// Resolve the exclusive endpoint relative to the selected mapping. A file
// offset at its end can simultaneously be the first byte of another section.
std::optional<std::uint32_t> mapped_end(const native::Image &image, std::string_view text,
                                       std::uint32_t start, std::span<const std::uint8_t> bytes,
                                       std::uint32_t continued_to=0) {
    const auto end = continued_to ? continued_to : start + static_cast<std::uint32_t>(bytes.size());
    if (text.starts_with("off:")) {
        const auto n=native::Image::number(text.substr(4));
        const auto offset=static_cast<std::uint64_t>(bytes.data()-image.bytes.data());
        if (n && *n>offset && *n-offset<=bytes.size()) return start+static_cast<std::uint32_t>(*n-offset);
        return {};
    }
    if (text.starts_with("va:")) {
        const auto n=native::Image::number(text.substr(3));
        if (n && *n>=image.pe.image_base && *n-image.pe.image_base==end) return end;
    }
    const auto mapped=image.resolve(text);
    if (mapped && *mapped>start && *mapped<=end) return mapped;
    const auto n=native::Image::number(text.starts_with("rva:") ? text.substr(4) : text);
    return n && *n==end ? std::optional{end} : std::nullopt;
}

// A bare RVA would reopen the first module on the next CLI invocation.
// Keep the original coordinate system across a VA-selected dump page.
static std::string page_address(const native::Image &image,std::string_view selection,std::uint64_t pos) {
    if (image.dump && selection.starts_with("va:"))
        return "va:0x"+native::hex_rva(image.dump->base+pos);
    return "0x"+native::hex_rva(pos);
}

NativeAnswer linear_assembly(const native::Image &image, std::string_view selection, std::uint32_t limit) {
    using Range = std::pair<std::uint32_t, std::uint32_t>;
    std::vector<Range> ranges;
    const bool all = selection == "all" || selection.starts_with("all@");
    std::optional<std::uint32_t> cursor;
    if (selection.starts_with("all@")) {
        cursor = image.resolve(selection.substr(4));
        if (!cursor) return selection_error("invalid linear assembly cursor");
    }
    bool named = false;
    if (image.symbols && !all) for (const auto &s:image.symbols->sections) {
        if (s.name!=selection) continue;
        if (named) return selection_error("ambiguous section name");
        named=true;
        if (s.size && image.at(s.rva).size()>=s.size) ranges.emplace_back(s.rva,s.rva+s.size);
    }
    std::uint16_t selected_id=0;
    if (image.dump && selection.starts_with("section@")) {
        cursor=image.resolve(selection.substr(8));
        if (cursor) for (const auto &s:image.pe.sections)
            if (*cursor>=s.rva && *cursor-s.rva<s.raw_size) { selected_id=s.dump_section; break; }
        if (!selected_id) return selection_error("invalid captured section cursor");
    }
    const auto resume_id=selected_id;
    const PeSection *missing=nullptr;
    for (const auto &s : image.pe.sections) {
        if (resume_id ? resume_id!=s.dump_section : all ? !(s.characteristics & 0x20000000u) : s.name!=selection) continue;
        if (!all && named && (!selected_id || s.dump_section!=selected_id)) return selection_error("ambiguous section name");
        selected_id=s.dump_section;
        named = true;
        if (s.rva >= image.pe.image_size) continue;
        const auto n = std::min(s.file_bytes(image.bytes.size()), image.pe.image_size - s.rva);
        if (n) {
            if (!image.windows || ranges.empty() || s.rva>=ranges.back().second)
                ranges.emplace_back(s.rva,image.available_end(s.rva,n));
        }
        else if (!image.symbols && s.virtual_bytes() && !missing) missing=&s;
    }
    NativeAnswer answer;
    answer.scope = "linear sweep; may include data or padding";
    if (!all && !named) {
        const auto split = selection.find("..");
        const auto start = image.resolve(selection.substr(0, split));
        if (!start) return address_error(image,selection.substr(0,split),"invalid linear assembly start");
        const auto bytes = image.physical_at(*start);
        if (bytes.empty()) {
            auto reason=missing_bytes(image,*start);
            return selection_error(reason.empty() ? "no file-backed bytes at start" : std::move(reason));
        }
        auto end = image.available_end(*start,bytes.size());
        if (split != selection.npos) {
            const auto boundary = mapped_end(image,selection.substr(split+2),*start,bytes,end);
            if (!boundary)
                return selection_error("range must fit one file-backed section; END is exclusive");
            end = *boundary;
        } else if (const auto fn = image.function_range(*start)) {
            answer.scope += fn->second <= end ? (image.symbols ? "; to function end" : "; to runtime-function end")
                                               : "; extent continues beyond file-backed bytes";
            end = std::min(end, fn->second);
        } else answer.scope += "; to section end";
        ranges.emplace_back(*start, end);
    }
    std::sort(ranges.begin(), ranges.end());
    if (ranges.empty()) return selection_error(missing ? unmapped_section(*missing,missing->rva) :
                                                "no file-backed bytes in selection");
    if (missing) answer.scope+="; "+unmapped_section(*missing,missing->rva);
    for (std::size_t i = 0; i < ranges.size(); ++i) {
        const auto [lo, hi] = ranges[i];
        if (i && lo < ranges[i-1].second) return selection_error("overlapping section mappings");
        if ((!image.dump && !unique_mapping(image,lo,hi)) || image.available_end(lo,image.physical_at(lo).size())<hi)
            return selection_error("ambiguous section mapping");
    }
    if (cursor && std::none_of(ranges.begin(), ranges.end(), [&](Range r){ return *cursor >= r.first && *cursor < r.second; }))
        return selection_error("cursor outside executable sections");
    for (const auto &[lo, hi] : ranges) {
        if (cursor && *cursor >= hi) continue;
        const auto start = cursor ? std::max(*cursor, lo) : lo;
        const auto window=image.physical_at(start);
        assembly_span(image,window.first(std::min<std::size_t>(hi-start,window.size())),start,limit,true,answer,hi);
        if (answer.next_rva) {
            const auto addr=page_address(image,selection,*answer.next_rva);
            answer.next_address = all ? "all@" + addr :
                selected_id && ranges.size()>1 ? "section@"+addr : addr+".."+page_address(image,selection,hi);
            break;
        }
    }
    return answer;
}

std::span<const std::uint8_t> captured_bytes(const native::Image &image,std::uint32_t rva,std::size_t &index) {
    const auto &ranges=image.dump->ranges;
    const auto after=std::ranges::upper_bound(ranges,rva,{},&DumpRange::rva);
    if (after==ranges.begin()) return {};
    const auto &range=*std::prev(after);
    const auto delta=rva-range.rva;
    if (delta>=range.size) return {};
    index=static_cast<std::size_t>(&range-ranges.data());
    return image.bytes.subspan(range.offset+delta,range.size-delta);
}

NativeAnswer raw_bytes(const native::Image &image, std::string_view selection, std::uint32_t limit) {
    const auto split = selection.find("..");
    auto head = selection.substr(0, split);
    const bool file = head.starts_with("off:") || head.starts_with("str:") || head.starts_with("wstr:") || head.starts_with("bstr:");
    auto start = file ? native::Image::number(head.substr(head.find(':') + 1))
                      : std::optional<std::uint64_t>{image.resolve(head)};
    // A section that isn't mapped can be read as file data only. It
    // never becomes a runtime address, code seed or reference target.
    std::span<const std::uint8_t> section_data;
    if (!start && !file && image.is_elf()) {
        const auto rva=native::Image::number(head.starts_with("rva:") ? head.substr(4) : head);
        if (rva && *rva<=UINT32_MAX) {
            section_data=native::elf_unmapped_data(image,static_cast<std::uint32_t>(*rva));
            if (!section_data.empty()) start=rva;
        }
    }
    if (!start || (file && *start >= image.bytes.size())) return address_error(image,head,"unmapped byte address");
    if (image.dump && head=="entry" && !image.has_entry())
        return selection_error(image.pe.error.empty() ? "image header declares no entry point" : image.pe.error);
    std::size_t index=0;
    auto bytes = !section_data.empty() ? section_data : file ? image.bytes.subspan(static_cast<std::size_t>(*start)) :
        image.dump ? captured_bytes(image,static_cast<std::uint32_t>(*start),index) : image.at(static_cast<std::uint32_t>(*start));
    if (bytes.empty()) {
        auto reason=missing_bytes(image,static_cast<std::uint32_t>(*start));
        if (reason.empty() && image.dump) return selection_error("+0x"+native::hex_rva(*start)+" not captured");
        return selection_error(reason.empty() ? "no file-backed bytes at address" : std::move(reason));
    }
    const auto continued=!file && image.dump && !image.dump->continued_to.empty()
        ? image.dump->continued_to[index] : 0u;
    const auto end = continued ? continued : *start + bytes.size();
    auto stop = end;
    if (split != selection.npos) {
        auto tail = selection.substr(split + 2);
        std::optional<std::uint64_t> n;
        if (file) {
            // These prefixes carry a file byte offset, not a character index.
            if (tail.starts_with("off:") || tail.starts_with("str:") || tail.starts_with("wstr:") || tail.starts_with("bstr:"))
                tail.remove_prefix(tail.find(':') + 1);
            n = native::Image::number(tail);
        }
        else if (!section_data.empty()) n=native::Image::number(tail.starts_with("rva:") ? tail.substr(4) : tail);
        else n = mapped_end(image,tail,static_cast<std::uint32_t>(*start),bytes,continued);
        if (!n || *n <= *start || *n > end) return selection_error("invalid byte range; END is exclusive");
        stop = *n;
    }
    const auto count = static_cast<std::size_t>(std::min<std::uint64_t>(stop - *start, limit));
    // Dump ranges are disjoint by construction and may include PE headers.
    if (section_data.empty() && !file && !image.dump && !unique_mapping(image,static_cast<std::uint32_t>(*start),*start+count))
        return selection_error("ambiguous section mapping at byte address");
    NativeAnswer answer;
    if (!section_data.empty())
        answer.scope="partial: ELF file-only section outside PT_LOAD at off:0x"+
                     native::hex_rva(section_data.data()-image.bytes.data());
    answer.requested_address=(file ? "off:0x" : "0x")+native::hex_rva(*start);
    answer.byte_dump.reserve(count * 3);
    for (auto left=count;left;) {
        const auto n=std::min(left,bytes.size());
        for (auto byte : bytes.first(n)) {
            if (!answer.byte_dump.empty()) answer.byte_dump += ' ';
            answer.byte_dump += hex_digits[byte >> 4];
            answer.byte_dump += hex_digits[byte & 15];
        }
        left-=n;
        if (!left) break;
        // Only the continued virtual interval above can exceed the first
        // span. Explicit file offsets always stay in physical file order.
        const auto &next=image.dump->ranges[++index];
        bytes=image.bytes.subspan(next.offset,next.size);
    }
    if (*start + count < stop) {
        answer.limited = true;
        if (file) answer.next_address="off:0x"+native::hex_rva(*start+count)+"..off:0x"+native::hex_rva(stop);
        else answer.next_address=page_address(image,head,*start+count)+".."+page_address(image,head,stop);
    }
    return answer;
}
std::string memory_access(const native::Image &image,std::uint32_t ip,std::uint32_t target,
                          const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
    if (native::address_hint(ins)) return {};
    for (unsigned i=0;i<ins.operand_count_visible;++i) {
        const auto &v=ops[i];
        if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
            native::xref::static_address(image,ip,ins,v)!=target) continue;
        // A register bit index is signed and can select a different word on
        // either side of the encoded address. Only the base is a direct xref.
        if (i==0 && native::bit_string_index(ins,ops))
            return "bit-string base (index "+std::string(ZydisRegisterGetString(ops[1].reg.value))+")";
        std::string action;
        if (v.actions & ZYDIS_OPERAND_ACTION_READ) action="read";
        else if (v.actions & ZYDIS_OPERAND_ACTION_CONDREAD) action="conditional-read";
        if (v.actions & ZYDIS_OPERAND_ACTION_MASK_WRITE) {
            if (!action.empty()) action+='/';
            action+=v.actions & ZYDIS_OPERAND_ACTION_WRITE ? "write" : "conditional-write";
        }
        return action;
    }
    return {};
}

NativeAnswer reference_query(const native::Image &image, native::ReferenceIndex &index,
                             const std::filesystem::path &cache, const NativeRequest &request, bool compact) {
    const bool direct_calls=request.location.starts_with("call:");
    const auto address=direct_calls ? request.location.substr(5) : request.location;
    if (address=="entry" && !image.has_entry()) return selection_error("image header declares no entry point");
    const bool big=address.starts_with("bstr:");
    const bool wide=big || address.starts_with("wstr:");
    const bool string_hit=wide || address.starts_with("str:");
    if (direct_calls && string_hit) return selection_error("call: requires a direct code address");
    const auto rva=string_hit ? image.resolve("off:"+std::string(address.substr(wide ? 5 : 4))) : image.resolve(address);
    if (!rva) return address_error(image,address,"invalid xref address (entry, hex RVA, dec:DECIMAL_RVA, va:HEX or off:HEX)");
    if (direct_calls && image.at(*rva,true).empty())
        return selection_error("call: requires a direct code address");
    const auto limit=request.limit, skip=request.skip;
    const bool describe_memory=request.describe_memory;
    const auto detail=compact ? native::xref::Detail::Compact : native::xref::Detail::Full;
    if (string_hit) return index.string_uses(image,cache,*rva,wide,limit,skip,detail,big);
    auto result = index.find(image, cache, *rva, limit, skip, detail,
                             direct_calls ? native::xref::Selection::DirectCalls : native::xref::Selection::All);
    if (!direct_calls && result.error.empty()) {
        if (auto label=native::debug::label(image,*rva,false,96);!label.empty()) result.scope+="; data "+label;
    }
    if (direct_calls) {
        // A positive row is an indexed direct call, not a complete
        // caller listing. The following Explain proves the site's owner
        // and checks that this exact target still matches its physical E8.
        if (result.error.empty() && !result.lines.empty()) result.direct_ref_target=*rva;
        return result;
    }
    // In a compact PE session a regular xref page can mix reads, jumps
    // and direct calls. Only a physical E8 to this exact RVA can focus.
    if (compact && !image.symbols && result.error.empty() && !result.lines.empty())
        result.direct_ref_target=*rva;
    if (!result.limited && result.error.empty() && !address.starts_with("off:"))
        index.slot_uses(image,cache,*rva,limit,skip,result);
    if (std::any_of(result.lines.begin(),result.lines.end(),[](const auto &l){ return l.text == "memory" || l.text == "via-iat"; }) &&
        (describe_memory || !image.import_slot_name(*rva).empty())) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand operands[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        for (auto &line : result.lines) {
            const bool via=line.text=="via-iat";
            if ((!via && line.text!="memory") || !native::intel_decoder().read(image.at(line.rva,true),ins,operands) ||
                !ins.operand_count_visible) continue;
            auto name = via ? image.import_slot_name(*rva) : native::import_target(image,line.rva,ins,operands[0]);
            if (!name.empty()) line.text = (ins.mnemonic == ZYDIS_MNEMONIC_CALL ? "call " : "jmp ") + name;
            else if (describe_memory) {
                auto action=memory_access(image,line.rva,*rva,ins,operands);
                if (!action.empty()) line.text=std::move(action);
            }
        }
    }
    return result;
}

// Select one direct caller without materializing the preceding rows.
// Release the index lock before the body lookup, which can consult the
// index itself. Keep the instruction separate from the folded body row.
template<class Cache>
NativeAnswer caller_instruction(const native::Image &image,native::ReferenceIndex &index,
                                Cache &cache,std::string_view address) {
    unsigned rank=1;
    if (const auto split=address.find(',');split!=address.npos) {
        const auto ordinal=address.substr(split+1);
        const auto end=ordinal.data()+ordinal.size();
        const auto parsed=std::from_chars(ordinal.data(),end,rank);
        if (parsed.ec!=std::errc{} || parsed.ptr!=end || !rank)
            return selection_error("expected caller:ADDRESS[,N] with N starting at 1");
        address=address.substr(0,split);
    }
    const auto key="call:"+std::string(address);
    NativeAnswer refs;
    {
        std::lock_guard lock(index.access);
        refs=reference_query(image,index,cache(),{NativeMode::References,key,1,rank-1,{}},true);
    }
    if (!refs.error.empty()) return refs;
    refs.caller_lookup=true;
    if (refs.lines.empty()) {
        refs.limited=false;
        return refs;
    }
    const auto pc=refs.lines.front().rva;
    const auto code=image.at(pc,true);
    ZydisDecodedInstruction call;
    ZydisDecodedOperand operands[ZYDIS_MAX_OPERAND_COUNT];
    if (!refs.direct_ref_target || !native::intel_decoder().read(code,call,operands) ||
        call.mnemonic!=ZYDIS_MNEMONIC_CALL || call.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
        !call.raw.imm[0].is_relative ||
        std::int64_t(pc)+call.length+call.raw.imm[0].value.s!=*refs.direct_ref_target)
        return selection_error("direct call does not match requested target");
    NativeAnswer instruction;
    assembly_span(image,code.first(call.length),pc,1,false,instruction);
    if (!instruction.error.empty()) return instruction;
    if (instruction.lines.empty()) return native::no_call_page();
    refs.selected_call=std::move(instruction.lines.front());
    return refs;
}

// The annotation key identifies *metadata*, not necessarily an IP. A
// language-specific data area belongs to its FDE. In particular it must
// never seed the executable graph just because a personality is shared.
using ExceptionPath=native::ExceptionPaths::Path;
// Only the owner of a complete physical range may contribute exception
// edges. A fragment selected with --from has a different entry contract.
const native::ExceptionPaths *graph_paths(const native::Image &image,native::FlowRange range,
                                          native::ExceptionCache &cache) {
    if (!range.end) return nullptr;
    const auto owner=image.runtime_piece(range.start);
    if (!owner || !primary_range(*owner,range.start,range.end) || !exception_key(image,*owner)) return nullptr;
    return &cache.get(*owner);
}

NativeAnswer handler_page(const native::ExceptionPaths &paths,std::uint32_t at,
                          unsigned limit,unsigned skip,bool exact) {
    NativeAnswer answer;
    const bool indexed=std::ranges::any_of(paths.paths,&ExceptionPath::mapped);
    if (!indexed && paths.unwind_notes.empty()) {
        if (!exact || paths.paths.empty()) return paths.page(limit,skip);
        answer.scope=paths.scope();
        if (answer.scope.find("protected PCs unknown")==answer.scope.npos) answer.scope+="; protected PCs unknown";
        return answer;
    }
    answer.scope=paths.scope()+"; protected ranges at +0x"+native::hex_rva(at);
    bool unmapped=false;
    for (const auto &p:paths.paths) {
        if (!p.mapped() && (indexed || exact)) unmapped=true;
        if ((indexed || exact) && !p.protects(at)) continue;
        if (skip) {--skip;continue;}
        if (answer.lines.size()==limit) {answer.limited=true;break;}
        answer.lines.push_back({p.entry,p.text(true)});
    }
    for (const auto &note:paths.unwind_notes) {
        if (!note.protects(at)) continue;
        if (skip) {--skip;continue;}
        if (answer.lines.size()==limit) {answer.limited=true;break;}
        answer.lines.push_back({note.entry,note.text()});
    }
    if (unmapped) answer.scope+="; actions without PC ranges omitted";
    return answer;
}
std::string exception_label(const native::ExceptionPaths &paths,std::uint32_t at,
                            std::uint32_t entry,std::optional<std::uint32_t> row_pc={}) {
    const auto &items=paths.paths;
    if (items.empty()) {
        if (!paths.gnu_roots) return {};
        if (paths.split_incomplete) return "partial: nested EH";
        return paths.format.find("unverified")==std::string::npos ? "LSDA lists no landing pads"
            : "LSDA lists no landing pads (personality unverified)";
    }
    const auto specific=at!=entry && std::any_of(items.begin(),items.end(),[&](const auto &p){
        return p.entry==at || p.resumes_at(at);
    });
    std::string result=specific ? "exception entry" : "normal flow; EH";
    if (at==entry && paths.gnu_roots && items.size()>1) {
        // LSDA has one row per protected range. Several rows can land at
        // the same address. Keep the first two distinct targets, not two
        // copies of the same target or an inferred extent for either.
        std::uint32_t first=items.front().entry,second=0;
        bool more=false;
        for (const auto &p:items) {
            if (p.entry==first || p.entry==second) continue;
            if (second) { more=true; break; }
            second=p.entry;
        }
        result+=" "+std::to_string(items.size())+" ranges, landing pad";
        if (second) result+='s';
        result+=" +0x"+native::hex_rva(first);
        if (second) result+=", +0x"+native::hex_rva(second);
        if (more) result+=", ...";
    } else {
        const bool scoped=!specific && at!=entry && std::ranges::any_of(items,&ExceptionPath::mapped);
        // A folded row can start at an earlier setup instruction.
        // Keep the interval whenever the row crosses its boundary.
        // Full requests and handlers always keep the protected ranges.
        const bool point=row_pc && scoped && paths.gnu_roots;
        unsigned matches=0;
        bool unmapped=false;
        for (const auto &p:items) {
            const bool resume=specific && p.resumes_at(at);
            if (specific && p.entry!=at && !resume) continue;
            if (scoped && !p.protects(at)) {
                unmapped|=!p.mapped();
                continue;
            }
            if (++matches>2) continue;
            result+=matches==1 ? " " : ", ";
            if (resume) result+="resume after ";
            result+=p.kind+" +0x"+native::hex_rva(p.entry);
            if (p.filter) result+=" via +0x"+native::hex_rva(p.filter);
            if (p.end && (!point || !p.protects(*row_pc)))
                result+=" for [+0x"+native::hex_rva(p.begin)+",+0x"+native::hex_rva(p.end)+")";
            else if (!p.ranges.empty()) result+=" ("+std::to_string(p.ranges.size())+" ranges)";
        }
        if (!matches) result=(point && *row_pc==at) ? "normal flow; outside listed EH ranges" :
                                   "normal flow; +0x"+native::hex_rva(at)+" outside listed EH ranges";
        if (matches>2) result+=" and "+std::to_string(matches-2)+" more";
        if (unmapped) result+="; actions without PC ranges";
        if (!specific && at!=entry && !scoped) result+="; protected PCs unknown";
    }
    if (paths.split_incomplete) result+="; partial: nested EH";
    if (!paths.trusted()) result+=" (layout only)";
    else if (paths.format.find("unverified")!=std::string::npos) result+=" (personality unverified)";
    return result;
}

using native::HandlerSite;

struct FunctionLocations {
    const native::Image &image;
    std::optional<native::FlowSession> &session;
    const std::list<native::RecentFunction> *recent = nullptr;
    const native::ReferenceIndex *index = nullptr;
    std::span<const std::uint64_t> reader_entries{};
    std::uint64_t selected_reader=0;
    native::ExceptionCache *exceptions=nullptr;

    native::InstructionPosition position(native::FlowRange range,std::uint32_t at,
                                         std::uint32_t *interior_start=nullptr,
                                         native::InstructionNeighbors *nearby=nullptr) const {
        using Position=native::InstructionPosition;
        if (recent) for (const auto &fn:*recent) {
            if (fn.verified_owner!=range || !fn.code || fn.code->overlap) continue;
            const auto &ops=fn.code->ops;
            auto it=ops.upper_bound(at);
            if (it!=ops.begin()) {
                --it;
                if (it->first==at) return Position::Start;
                if (at-it->first<it->second.ins.length) {
                    if (interior_start) *interior_start=it->first;
                    if (nearby) {
                        nearby->observe(at,it->first);
                        if (++it!=ops.end()) nearby->observe(at,it->first);
                    }
                    return Position::Interior;
                }
            }
            if (fn.code->resume_rva==at) return Position::Fallthrough;
        }
        if (!session) session.emplace(image);
        return session->position(range,at,interior_start,nearby);
    }
    static bool known(native::InstructionPosition position) {
        return position==native::InstructionPosition::Start || position==native::InstructionPosition::Fallthrough;
    }
    static bool unlisted(native::InstructionPosition position) {
        return position==native::InstructionPosition::Unreached || position==native::InstructionPosition::Unknown;
    }
    std::vector<std::uint32_t> incoming_jumps(const native::Image::RuntimePiece &owner,
                                              const native::ExceptionPaths *paths) const {
        std::vector<std::uint32_t> direct;
        if (index && !image.symbols && owner.win64_unwind)
            direct=index->external_entries(image,owner.begin,owner.end);
        if (exceptions && paths && paths->gnu_roots &&
            (image.is_elf() || (!image.symbols && owner.win64_unwind))) {
            const auto split=exceptions->split_entries(owner);
            if (!split.empty()) {
                direct.insert(direct.end(),split.begin(),split.end());
                std::sort(direct.begin(),direct.end());
                direct.erase(std::unique(direct.begin(),direct.end()),direct.end());
            }
        }
        return direct;
    }
    static std::vector<std::uint32_t> secondary_entries(const native::Image::RuntimePiece &owner,
            const native::ExceptionPaths *paths,const std::vector<std::uint32_t> &direct) {
        auto roots=direct;
        if (paths && paths->trusted()) {
            const auto add=[&](auto ip) {
                if (ip>owner.begin && ip<owner.end && (roots.empty() || roots.back()!=ip)) roots.push_back(ip);
            };
            for (const auto &path:paths->paths) {
                add(path.entry);
                for (auto resume:path.continuations) add(resume);
                if (roots.size()>4096) return {};
            }
            std::sort(roots.begin(),roots.end());
            roots.erase(std::unique(roots.begin(),roots.end()),roots.end());
        }
        return roots;
    }
    // Only redirect a body page when the selected instruction is
    // outside the primary graph. A shared destination is decoded as a
    // fragment, never with one landing pad's values or frame state.
    std::optional<std::uint32_t> exception_page(const native::Image::RuntimePiece &owner,
            const native::ExceptionPaths &paths,std::uint32_t at,HandlerSite &eh) const {
        if (at==owner.entry || !paths.trusted()) return {};
        if (owner.begin!=owner.entry || owner.end!=owner.entry_end ||
            at<=owner.begin || at>=owner.end) return exception_root(owner,paths,at);
        eh.checked=true;
        eh.at=at;
        for (const auto &p:paths.paths) if (p.entry==at || p.resumes_at(at)) return at;
        const native::FlowRange primary{owner.begin,owner.end};
        if (!session) session.emplace(image);
        if (!unlisted(session->position(primary,at))) return {};
        const auto direct=incoming_jumps(owner,&paths);
        const auto roots=secondary_entries(owner,&paths,direct);
        if (roots.empty()) return {};
        if (const auto site=session->secondary_anchor(primary,roots,at,direct,&paths)) {
            eh.local_only=site->local_only;
            eh.shared=!site->sole;
            eh.via_jump=site->via_jump;
            eh.at=site->sole ? site->sole : site->start;
            return site->start;
        }
        return {};
    }
    // A shared cleanup or a split cold range may have several independent
    // entries. Consider higher roots too, since they can branch back to
    // the use. Build one graph for all the evidence already available.
    std::optional<NativeAnswer> secondary_evidence(const native::Image::RuntimePiece &owner,
            const native::ExceptionPaths *paths,std::uint32_t at,NativeMode mode,std::string_view reg,
            unsigned limit,unsigned skip=0,bool terse=false,bool source_map=false) const {
        if (owner.begin!=owner.entry || owner.end!=owner.entry_end ||
            at<=owner.begin || at>=owner.end) return {};
        const native::FlowRange primary{owner.begin,owner.end};
        if (!unlisted(position(primary,at))) return {};
        const auto direct=incoming_jumps(owner,paths);
        const auto conditional=[&]() -> std::optional<NativeAnswer> {
            // A single PE runtime range establishes the byte extent
            // even when the function has no unwind program.
            if (image.symbols || !session || !image.pe.pe64 || image.pe.machine!=0x8664 ||
                image.go_code(owner.entry)) return {};
            return session->conditional_local(primary,at,mode,reg,limit,skip,terse);
        };
        if (mode==NativeMode::Explain && direct.empty() && (!paths || !paths->gnu_roots)) return conditional();
        const auto roots=secondary_entries(owner,paths,direct);
        if (roots.empty()) return conditional();
        std::uint32_t sole=0;
        auto result=session->secondary_local(primary,roots,at,mode,reg,limit,skip,sole,direct,terse,nullptr,paths);
        if (!result) return conditional();
        if (!result->error.empty()) return result;
        if (mode==NativeMode::Explain && sole && sole<=at) {
            auto page=native::explain_function(image,sole,owner.end,mode,limit,skip,nullptr,true,nullptr,
                                               {false,terse,at,{},true,source_map});
            if (page.error.empty()) return page;
        }
        if (!result->scope.empty()) result->scope+="; ";
        if (sole && paths && paths->trusted() &&
            std::ranges::any_of(paths->paths,[&](const auto &p){return p.entry==sole || p.resumes_at(sole);})) {
            if (terse && mode==NativeMode::Branch && paths->gnu_roots &&
                paths->format.find("unverified")==std::string::npos)
                result->scope+="landing pad +0x"+native::hex_rva(sole);
            else result->scope+=exception_label(*paths,sole,owner.entry);
        } else if (sole) result->scope+="via +0x"+native::hex_rva(sole);
        else {
            result->scope+=direct.empty() ? "EH" : "secondary entries";
            if (paths && paths->format.find("unverified")!=std::string::npos)
                result->scope+="; personality unverified";
        }
        return result;
    }
    // Preserve a normal answer, including its protected PC range.
    // A pinned primary owner can still reach a cleanup through unwind
    // edges. A fragment never inherits its enclosing entry's facts.
    std::optional<NativeAnswer> missing_point(native::FlowRange range,std::uint32_t at,
            const NativeRequest &request,bool handler,std::string_view reg,unsigned limit) const {
        if (request.from.empty()) {
            if (handler) return {}; // Already tried the handler roots.
        } else if (!handler || !exceptions) return {};
        const auto owner=image.runtime_piece(at);
        if (!owner) return {};
        const native::ExceptionPaths *paths=nullptr;
        if (handler) {
            if (!primary_range(*owner,range.start,range.end) || !exception_key(image,*owner)) return {};
            paths=&exceptions->get(*owner);
            if (!paths->trusted()) return {};
        }
        return secondary_evidence(*owner,paths,at,request.mode,reg,limit,
            request.mode==NativeMode::Guards ? request.skip : 0,request.mode!=NativeMode::Origin && request.terse_blocks);
    }
    // An exception transfer starts a different data-flow context. Never
    // merge its incoming registers or flags into the ordinary function.
    std::optional<std::uint32_t> exception_root(const native::Image::RuntimePiece &owner,
            const native::ExceptionPaths &paths,std::uint32_t at) const {
        if (at==owner.entry || !paths.trusted()) return {};
        std::vector<std::uint32_t> roots;
        for (const auto &p:paths.paths) {
            if (p.entry==at || p.resumes_at(at)) return at;
            auto add=[&](auto dest) {
                if (dest>=owner.begin && dest<at && dest!=owner.entry) roots.push_back(dest);
            };
            add(p.entry);
            for (auto dest:p.continuations) add(dest);
        }
        if (roots.empty()) return {};
        // A saved fragment establishes instruction boundaries, not reachability
        // from the normal entry. Consult the graph of each root independently.
        if (!session) session.emplace(image);
        if (session->position({owner.entry,owner.entry_end},at)!=native::InstructionPosition::Unreached) return {};
        std::sort(roots.begin(),roots.end());
        roots.erase(std::unique(roots.begin(),roots.end()),roots.end());
        // Exact entry lookup above has no such limit. Bound speculative
        // walks when a function has a large number of cleanup funclets.
        unsigned probes=0;
        std::optional<std::uint32_t> found;
        for (auto root:roots) {
            if (++probes>8) return {};
            const auto pos=session->position({root,owner.end},at);
            if (pos==native::InstructionPosition::Unreached) continue;
            if (found || !known(pos)) return {};
            found=root;
        }
        return found;
    }
    static void qualify(NativeAnswer &answer,bool verified,const native::InstructionNeighbors &nearby={}) {
        if (verified || !answer.error.empty()) return;
        if (!answer.scope.empty()) answer.scope+="; ";
        answer.scope+="partial: starting instruction boundary unverified"+nearby.note();
    }
    std::optional<std::uint32_t> nearby_image_entry(std::uint32_t at) const {
        const auto start=image.pe.entry_rva;
        if (!image.has_entry() || at<start || at-start>=65536) return {};
        const auto size=std::size_t(at-start)+1;
        if (size>image.at(start,true).size() || (at!=start && image.runtime_piece(start)) || !image.contiguous_code(start,size) ||
            image.inferred_length(start,size)<size) return {};
        return start;
    }
    std::optional<std::uint32_t> candidate(std::uint32_t at) const {
        if (index) {
            if (const auto root=index->reader_entry(at,reader_entries,selected_reader)) return root;
        }
        if (auto named=image.preceding_export(at)) return named;
        return nearby_image_entry(at);
    }
    std::optional<native::FlowRange> select(std::uint32_t at,const std::optional<native::Image::RuntimePiece> &owner,
                                            bool indexed=false,native::InstructionNeighbors *nearby=nullptr) const {
        if (owner && image.is_elf() && (indexed || at!=owner->entry)) {
            if (const auto primary=native::primary_elf_frame(image,owner->begin,owner->end)) {
                const native::FlowRange range{primary->first,primary->second};
                const auto boundary=position(range,at,nullptr,nearby);
                if (boundary==native::InstructionPosition::Start) return range;
                if (boundary==native::InstructionPosition::Interior) return {};
            }
        }
        if (owner) return native::FlowRange{owner->entry,owner->entry_end};
        if (const auto start=candidate(at); start && *start!=at) {
            const native::FlowRange inferred{*start,{}};
            const auto boundary=position(inferred,at,nullptr,nearby);
            if (boundary==native::InstructionPosition::Start) return inferred;
            if (boundary==native::InstructionPosition::Interior) return {};
        }
        return native::FlowRange{at,{}};
    }
    const char *fragment_error(native::FlowRange range,std::uint32_t at,
                               const std::optional<native::Image::RuntimePiece> &piece,bool &verified,
                               native::InstructionNeighbors &nearby) const {
        constexpr auto outside="--from must point to executable bytes within the selected function range";
        const bool split=range.end && piece && piece->entry!=range.start && image.is_elf() &&
            native::primary_elf_frame(image,piece->begin,piece->end)==std::pair{range.start,*range.end};
        if (range.end && (!piece || (piece->entry!=range.start && !split))) return outside;
        if (at==range.start) return nullptr;
        std::size_t delta=0, span=0;
        if (!range.end) {
            if (at<range.start) return outside;
            delta=at-range.start;
            if (delta>=image.at(range.start,true).size() || !image.contiguous_code(range.start,delta+1)) return outside;
            span=image.inferred_length(range.start,delta+1);
            if (delta>span) return outside;
        }
        const auto boundary=position(range,at,nullptr,&nearby);
        if (boundary==native::InstructionPosition::Interior) return "--from points inside a decoded instruction";
        if (split && boundary!=native::InstructionPosition::Start) return outside;
        verified=known(boundary) || (piece && piece->begin==at);
        // A leaf can fall directly into an unwind-covered continuation. An
        // adjacent entry after a return has no such edge.
        if (!range.end && delta==span && boundary!=native::InstructionPosition::Fallthrough) return outside;
        if (!range.end && boundary==native::InstructionPosition::Unreached)
            return "--from not reached from the selected function entry";
        return nullptr;
    }
};

struct FunctionHistory {
    using List=std::list<native::RecentFunction>;
    List functions;
    native::FieldCache helpers;

    // Keep the short list for validation, fragments, and sequential work.
    // A lookup by callee often revisits a caller long after these eight
    // slots have turned over. Only retain extra plans after such a miss.
    static constexpr std::size_t active=8,capacity=512,budget=128u<<20;
    std::array<std::uint32_t,1024> departed{};
    struct Saved { List::iterator position; std::size_t cost; };
    List inactive;
    std::unordered_map<std::uint32_t,Saved> by_entry;
    std::size_t cost=0,reuse=0;

    std::uint32_t &previous(std::uint32_t start) {
        return departed[(start*0x9e3779b1u)>>22];
    }
    void discard(bool recycle) {
        auto last=std::prev(inactive.end());
        const auto found=by_entry.find(last->entry);
        cost-=found->second.cost;
        by_entry.erase(found);
        if (recycle) functions.splice(functions.end(),inactive,last);
        else inactive.pop_back();
    }
    void retire(bool replace) {
        auto last=std::prev(functions.end());
        auto &fn=*last;
        if (!fn.body || !fn.code || !fn.code->bound || fn.code->fragment || fn.code->inferred ||
            fn.code->windowed || fn.code->overlap || fn.code->resume_rva ||
            fn.verified_owner!=native::FlowRange{fn.entry,fn.code->bound}) return;
        previous(fn.entry)=fn.entry;
        if (!reuse || by_entry.contains(fn.entry)) return;
        // Charge the actual instruction pages and row arrays. Allow
        // additional space for maps, strings and lazily rendered values.
        std::size_t transfers=0;
        for (const auto &[ip,note]:fn.code->transfers)
            transfers+=sizeof(native::TransferNotes::value_type)+4*sizeof(void*)+note.storage_bytes();
        const auto bytes=fn.pool.trim_spare_pages()+sizeof(fn)+fn.series.storage_bytes()+fn.float_result.storage_bytes()+transfers+
            (fn.body->rows.capacity()+fn.body->alternatives.capacity())*sizeof(native::BodyRow)+
            fn.code->ops.size()*160+fn.code->known_calls.size()*512+fn.code->sysv_bytes+
            (fn.code->cfg ? fn.code->cfg->storage_bytes() : 0)+
            (fn.code->cfg_eh ? fn.code->cfg_eh->storage_bytes() : 0);
        if (bytes>budget) return;
        by_entry.emplace(fn.entry,Saved{last,bytes});
        cost+=bytes;
        inactive.splice(inactive.begin(),functions,last);
        while (cost>budget || inactive.size()>capacity) {
            discard(replace);
            replace=false;
        }
    }

    List::iterator acquire(native::FlowRange range,bool fragment,NativeMode mode,bool whole_body,
                           bool copy_plan) {
        const auto current=std::find_if(functions.begin(),functions.end(),[&](const auto &fn){
            return fn.matches(range.start,range.end,fragment,mode);
        });
        if (current!=functions.end()) return current;
        if (whole_body && range.end) {
            if (!inactive.empty()) {
                auto hit=by_entry.find(range.start);
                if (hit!=by_entry.end()) {
                    auto pos=hit->second.position;
                    if (pos->verified_owner==range && pos->matches(range.start,range.end,false,mode)) {
                        reuse=capacity;
                        cost-=hit->second.cost;
                        by_entry.erase(hit);
                        // Splicing keeps all instruction, row and decoder
                        // references stable, including the owning pool.
                        functions.splice(functions.begin(),inactive,pos);
                        if (functions.size()>active) {
                            retire(false);
                            if (functions.size()>active) functions.pop_back();
                        }
                        return pos;
                    }
                }
            }
            if (range.start && previous(range.start)==range.start) reuse=capacity;
        }
        if (reuse) --reuse;
        else if (!inactive.empty()) discard(false);
        if (functions.size()==active) retire(true);
        if (functions.empty() || (functions.size()<active && functions.back().code)) functions.emplace_back();
        auto slot=std::prev(functions.end());
        if (copy_plan) prepare_other_view(range,*slot);
        return slot;
    }

    const native::FunctionCode *decoded(native::FlowRange range) const {
        if (range.end) for (const auto &fn:functions) {
            if (fn.entry==range.start && fn.verified_owner==range && fn.code &&
                fn.code->bound==range.end && !fn.code->fragment) return &*fn.code;
        }
        return nullptr;
    }

    // Explain may hide a flag write that decompile must show. Start the
    // other plan with only the decoded instructions and discovery facts.
    // The two entries own their nodes and can be evicted independently.
    void prepare_other_view(native::FlowRange range,native::RecentFunction &slot) const {
        const auto prior=std::find_if(functions.begin(),functions.end(),[&](const auto &fn){
            return fn.entry==range.start && fn.verified_owner==range && fn.body && fn.body->separate_views;
        });
        if (prior==functions.end() || &*prior==&slot || !prior->code || !range.end) return;
        const auto &src=*prior->code;
        // A split body may already count a wraparound edge added during
        // layout. Leave it and all incomplete or unverified graphs alone.
        if (src.bound!=range.end || src.inferred || src.fragment || src.windowed || src.resume_rva ||
            src.overlap || !src.partial.empty() || src.ops.empty() || src.ops.size()>4096 ||
            src.ops.begin()->first!=range.start ||
            std::uint64_t(src.ops.rbegin()->first)+src.ops.rbegin()->second.ins.length>*range.end) return;

        slot.reset(range.start);
        auto &code=*slot.code;
        code.bound=range.end;
        // A later flag pass can also set has_targets for a detached
        // conditional exit. Only seed the original in-function edges.
        code.has_targets=!src.switches.empty() || !src.jumps.empty();
        code.back_edge=src.back_edge;
        code.switch_edges_closed=src.switch_edges_closed;
        code.switches=src.switches;
        code.transfers=src.transfers;
        code.jumps=src.jumps;
        for (const auto &[ip,old]:src.ops) {
            auto &op=code.ops.try_emplace(code.ops.end(),ip)->second;
            op.ins=old.ins;
            // FunctionOp holds visible operands only. data_operands
            // re-reads implicit register and memory effects on demand.
            std::copy_n(old.ops,old.ins.operand_count_visible,op.ops);
            op.direct=old.direct;
            op.incoming=old.incoming;
            op.no_return=old.no_return;
            op.non_branch_entry=old.non_branch_entry;
            op.indirect_entry=old.indirect_entry;
            if (!code.has_targets)
                code.has_targets=op.non_branch_entry || (op.direct && *op.direct>=range.start && *op.direct<*range.end);
        }
        // Counted edges include indirect call entries and switch aliases.
        // Rebuild only the links, without counting any target twice.
        auto next=code.ops.begin();
        for (const auto &[ip,old]:src.ops) {
            if (old.destination) {
                const auto target=old.direct ? code.ops.find(*old.direct) : code.ops.end();
                if (target==code.ops.end()) {
                    slot.code.reset(); // Fall back to ordinary discovery.
                    return;
                }
                next->second.destination=&target->second;
            }
            ++next;
        }
    }
};

NativeAnswer query_image(const native::Image &image, const std::filesystem::path &path,
                         const NativeRequest &request,std::uint32_t limit,FunctionHistory *history,
                         std::optional<native::FlowSession> &flow,
                         HandlerSite &eh,native::ExceptionCache &exceptions,const native::ReferenceIndex &index,
                         const native::CallerLookup &lookup,bool call_selector=false) {
    NativeAnswer answer;
    auto *recent=history ? &history->functions : nullptr;
    // Recursive case and callback selection changes the owner. A callee
    // without a handler must not inherit one from the requesting wrapper.
    eh={};
    auto &handler=eh.handler;
    const auto mode=request.mode;
    const auto location=request.location,from=request.from;
    const auto skip=request.skip;
    if (mode == NativeMode::LinearAssembly) return linear_assembly(image, location, limit);
    const bool direct_prefix=mode==NativeMode::Calls && !request.direct_calls && location.starts_with("direct:");
    std::string_view address = direct_prefix ? location.substr(7) : location, reg;
    if (mode == NativeMode::Origin) {
        const auto split = address.find(',');
        if (split == address.npos) {
            answer.error = "expected --origin=LOCATION,OPERAND";
            return answer;
        }
        reg = address.substr(split + 1);
        address = address.substr(0, split);
    }
    if (address == "entry" && !image.has_entry()) {
        answer.error = "image header declares no entry point";
        return answer;
    }
    const bool all_handlers=mode==NativeMode::Handlers && address.starts_with("func:");
    const bool pc_only=mode==NativeMode::Handlers && address.starts_with("pc:");
    if (all_handlers || pc_only) address.remove_prefix(all_handlers ? 5 : 3);
    auto rva=image.resolve(address);
    std::optional<std::uint32_t> case_index;
    bool list_mappings=false,select_mapping=false;
    std::optional<std::uint64_t> caller_value;
    const bool body=mode==NativeMode::Explain || mode==NativeMode::Decompile;
    if (!rva && body && !call_selector && address.ends_with(']')) {
        const auto open=address.rfind('[');
        if (open==address.npos || open+1>=address.size()-1)
            return selection_error("expected SWITCH[decimal case index]");
        const auto number=address.substr(open+1,address.size()-open-2);
        std::uint64_t value=0;
        const auto end=number.data()+number.size();
        list_mappings=number=="*";
        select_mapping=number.starts_with("0x");
        if (!list_mappings) {
            const auto parsed=std::from_chars(number.data()+(select_mapping ? 2 : 0),end,value,select_mapping ? 16 : 10);
            if (parsed.ec!=std::errc{} || parsed.ptr!=end || (!select_mapping && value>UINT32_MAX))
                return selection_error(select_mapping ? "expected transfer[0xVALUE]" : "expected SWITCH[decimal case index]");
            if (select_mapping) caller_value=value;
        }
        if (!from.empty()) return selection_error("case selection already specifies a fragment");
        if (value<=UINT32_MAX) case_index=static_cast<std::uint32_t>(value);
        address=address.substr(0,open);
        rva=image.resolve(address);
    }
    if (!rva && !image.symbols && (address.starts_with("export:") || address.starts_with("sym:"))) {
        const auto dest=image.lookup_export(address.substr(address.find(':')+1));
        if (dest.ambiguous) return selection_error("ambiguous export: use an explicit RVA");
        if (!dest.forwarder.empty()) return selection_error("forwarded export has no local body: "+std::string(dest.forwarder));
    }
    if (!rva) return address_error(image,address,"invalid or unmapped address (entry, hex RVA, va:HEX or off:HEX)");
    if (!image.symbols && image.at(*rva).empty()) {
        if (auto reason=missing_bytes(image,*rva);!reason.empty()) return selection_error(std::move(reason));
    }
    if (call_selector) {
        if (!from.empty()) return selection_error("call: already selects a body page");
        if (image.at(*rva,true).empty()) return native::no_call_page();
    }
    // Logical function queries can name an exported incremental-link
    // thunk. Keep direct edge enumeration, explicit PCs and instruction
    // views physical. A leaf without unwind metadata additionally needs
    // its unique CodeView public to agree with the thunk's export.
    const bool logical=(mode==NativeMode::Calls && !request.direct_calls && !direct_prefix) ||
        (mode==NativeMode::Handlers && !pc_only) || mode==NativeMode::Fields || mode==NativeMode::Decompile;
    if (logical && from.empty() && !image.project && !call_selector &&
        !case_index && !list_mappings && !select_mapping && !request.selected_reader) {
        if (const auto target=image.incremental_target(*rva)) {
            const auto name=image.export_label(*rva,256);
            if (!name.empty() && image.export_aliases(*target).empty()) {
                const auto *pdb=image.local_pdb();
                const auto declared=pdb ? pdb->public_label(image,*target) : std::string{};
                if ((!declared.empty() && declared==name) || (declared.empty() && image.function_home(*target))) {
                    auto child=request;
                    const auto at="0x"+native::hex_rva(*target);
                    const auto where=all_handlers ? "func:"+at : at;
                    child.location=where;
                    child.reader_entries={};
                    child.direct_call_owner=0;
                    child.direct_ref_target={};
                    auto result=query_image(image,path,child,limit,history,flow,eh,exceptions,index,lookup);
                    if (result.error.empty()) {
                        if (!result.scope.empty()) result.scope+="; ";
                        result.scope+="function +0x"+native::hex_rva(*target);
                    }
                    return result;
                }
            }
        }
    }
    FunctionLocations locations{image,flow,recent,&index,request.reader_entries,request.selected_reader,&exceptions};
    native::InstructionNeighbors nearby;
    if (mode==NativeMode::Handlers) {
        if (image.at(*rva,true).empty()) return selection_error("address has no executable file bytes");
        if (auto fn=image.runtime_piece(*rva)) {
            const auto &paths=exceptions.get(*fn,true);
            // A pointer to a literal frequently lands on the preparation
            // of a call, just before the LSDA's half-open interval. Do not
            // attribute handlers to an unprotected PC when opening its owner.
            const bool owner=!pc_only && (all_handlers || request.handler_owner || *rva==fn->entry ||
                (paths.gnu_roots && !paths.paths.empty() && std::ranges::none_of(paths.paths,
                    [&](const auto &row) { return row.protects(*rva); })));
            if (!owner) return handler_page(paths,*rva,limit,skip,pc_only);
            auto page=paths.page(limit,skip);
            if (*rva!=fn->entry) page.scope+="; function +0x"+native::hex_rva(fn->entry);
            return page;
        }
        answer.scope=image.is_elf() ? "no ELF unwind entry" : "no PE unwind entry";
        return answer;
    }
    if (mode == NativeMode::Branch || mode == NativeMode::Origin) {
        auto containing = image.function_home(*rva,&handler);
        if (image.is_elf() && containing)
            if (auto f=native::elf_eh_frame(image,containing->first,containing->second)) handler=f->lsda;
        const bool terse=mode==NativeMode::Branch && request.terse_blocks;
        bool abnormal=false,normal_branch=false;
        if (handler) eh.at=*rva;
        if (handler && from.empty()) {
            eh.checked=true;
            const auto owner=*image.runtime_piece(*rva);
            const auto &paths=exceptions.get(owner);
            if (auto result=locations.secondary_evidence(owner,&paths,*rva,mode,reg,limit,0,terse)) {
                eh.handler=0;
                return std::move(*result);
            }
            if (auto ip=locations.exception_root(owner,paths,*rva)) {
                containing=std::pair{*ip,owner.end};
                eh.at=*ip;
                abnormal=true;
            } else if (terse && paths.trusted() && paths.format.find("unverified")==std::string::npos) {
                // This is a query about the branch's own flags. Keep
                // normal and exceptional predecessors distinct without
                // repeating unrelated protected PC ranges on every row.
                normal_branch=true;
            }
        }
        const auto reader=containing ? std::nullopt : index.reader_entry(*rva,request.reader_entries,request.selected_reader);
        const auto named=containing || reader ? reader : image.preceding_export(*rva);
        const auto root=containing ? std::optional{containing->first} : named ? named : locations.nearby_image_entry(*rva);
        auto start=root.value_or(*rva);
        bool verified=true;
        if (!from.empty()) {
            const auto at = image.resolve(from);
            const auto source = at ? image.function_home(*at) : std::nullopt;
            if (!at || image.at(*at,true).empty()) return address_error(image,from,"invalid --from code address");
            const auto anchor=source ? std::optional{source->first} : locations.candidate(*at);
            verified=anchor==*at;
            if (anchor && *at!=*anchor) {
                const native::FlowRange range{*anchor,source ? std::optional{source->second} : std::nullopt};
                const auto boundary=locations.position(range,*at,nullptr,&nearby);
                if (boundary==native::InstructionPosition::Interior)
                    return selection_error("--from points inside a decoded instruction"+nearby.note());
                verified=locations.known(boundary);
            }
            if (*at>*rva && (!source || source!=containing)) return selection_error("invalid --from code address");
            start = *at;
        }
        const bool entry = !abnormal && ((containing && containing->first == start) || named==start);
        const auto region = from.empty() ? containing : image.function_range(start);
        const auto range = native::FlowRange{start,region ? std::optional{region->second} : std::nullopt};
        if (!from.empty() || root) {
            if (!flow) flow.emplace(image);
            const auto *saved=history && entry && verified ? history->decoded(range) : nullptr;
            auto result=flow->local(range,*rva,mode,reg,limit,entry,saved,terse,
                graph_paths(image,range,exceptions));
            if (containing && result.lines.empty() && result.error.empty()) {
                if (auto side=locations.missing_point(range,*rva,request,handler,reg,limit)) {
                    eh={};
                    return std::move(*side);
                }
            }
            if (mode==NativeMode::Branch && result.lines.empty() && result.error.empty()) {
                auto instruction=native::branch_instruction(image,*rva,terse);
                instruction.scope=std::move(result.scope);
                result=std::move(instruction);
            } else if (normal_branch && result.error.empty() && !result.lines.empty()) {
                handler=0;
                if (!result.scope.empty()) result.scope+="; ";
                result.scope+="normal flow";
            }
            if (named && (reader || image.symbols) && from.empty() && result.error.empty()) {
                if (!result.scope.empty()) result.scope+="; ";
                result.scope+=(reader ? "reader entry +0x" : "symbol entry +0x")+native::hex_rva(*named);
            }
            locations.qualify(result,verified,nearby);
            return result;
        }
        if (mode==NativeMode::Branch) return native::branch_instruction(image,*rva,terse);
        return native::origin_query(image,*rva,*rva,reg,limit);
    }
    if (mode==NativeMode::Assembly) {
        const auto bytes=image.physical_at(*rva,true);
        if (bytes.empty() && !image.at(*rva).empty())
            return selection_error("+0x"+native::hex_rva(*rva)+" is non-executable data");
        if (bytes.empty()) return selection_error("address has no file-backed executable bytes");
        assembly_span(image,bytes,*rva,limit,false,answer,image.available_end(*rva,bytes.size()));
        if (image.dump && answer.next_rva && address.starts_with("va:"))
            answer.next_address=page_address(image,address,*answer.next_rva);
        return answer;
    }
    if (mode == NativeMode::Explain || mode == NativeMode::Decompile || mode == NativeMode::FunctionAssembly ||
        mode == NativeMode::Calls || mode == NativeMode::Fields || mode == NativeMode::Ghidra) {
        auto owner=image.runtime_piece(*rva);
        auto selected=locations.select(*rva,owner,list_mappings || case_index.has_value() || select_mapping,&nearby);
        // An inherited cold frame is not entered like a function. Starting
        // at its lowest address (often a trap) would hide the other arms.
        // Report all calls from its verified logical owner. Handlers and
        // raw assembly queries still select the physical record directly.
        bool cold_calls=false;
        // call:PC must use the same multi-root listing as calls direct:.
        // An address inside an instruction still fails the boundary test.
        const bool cold_site=call_selector && image.is_elf() && !image.project && selected && from.empty();
        if ((mode==NativeMode::Calls || cold_site) && owner) {
            std::optional<std::pair<std::uint32_t,std::uint32_t>> main;
            if (image.is_elf() && native::elf_eh_frame(image,owner->begin,owner->end))
                main=native::primary_elf_frame(image,owner->begin,owner->end);
            else if (!image.symbols && owner->win64_unwind && owner->handler && owner->entry==*rva)
                main=native::primary_mingw_frame(image,*owner);
            if (main && (cold_site || owner->entry==*rva || (selected && selected->start==main->first))) {
                owner=image.runtime_piece(main->first);
                selected=native::FlowRange{main->first,main->second};
                cold_calls=true;
            }
        }
        if (!selected) return selection_error("address inside a decoded instruction"+nearby.note());
        nearby={};
        // A naked byte address cannot certify its own instruction boundary.
        if (call_selector && !owner && selected->start==*rva && locations.candidate(*rva)!=rva)
            return native::no_call_page();
        if (list_mappings || select_mapping) {
            if (!flow) flow.emplace(image);
            auto unresolved_target=[&] {
                return "; unresolved indirect target at +0x"+native::hex_rva(*rva);
            };
            auto qualify_target=[&](NativeAnswer &result,const std::string &condition) {
                // Keep the premise on the selected page, including a
                // one-row continuation with no surrounding scope.
                for (auto &line:result.lines) line.text=condition+" "+line.text;
                result.scope+=unresolved_target();
            };
            const auto map=flow->dispatch_mappings(*selected,*rva);
            const auto entries=map.rows;
            if (entries.empty()) {
                if (list_mappings && *rva!=selected->start) {
                    if (auto page=flow->table_cases(*selected,*rva,limit,skip)) return std::move(*page);
                }
                const auto cases=flow->call_cases(*selected,*rva,caller_value);
                if (cases.rows.empty()) {
                    if (list_mappings) {
                        if (*rva==selected->start) {
                            if (const auto *states=flow->entry_states(*selected)) return states->page(image,limit,skip);
                            if (auto page=native::entry_table_page(*flow,*selected,limit,skip))
                                return std::move(*page);
                        }
                        if (auto page=native::target_page(image,*flow,*selected,*rva,limit,skip,request.source_map))
                            return std::move(*page);
                    }
                    const auto rows=native::callback_bindings(image,*flow,*selected,*rva,lookup);
                    if (rows.empty()) {
                        // Only an explicit mapping lookup may ask the
                        // reference index for possible callback writers.
                        bool partial=false;
                        const auto writes=native::xref::observed_callback_writes(image,*flow,*selected,*rva,lookup,&partial);
                        const std::string note=partial ? "; partial writer coverage" : "";
                        if (writes.empty()) return selection_error("no conditional mappings at this transfer"+note);
                        if (list_mappings) {
                            answer.scope="conditional callback targets by write RVA"+unresolved_target()+note;
                            for (const auto &row:std::span(writes).subspan(std::min<std::size_t>(skip,writes.size()))) {
                                if (answer.lines.size()==limit) {answer.limited=true;break;}
                                answer.lines.push_back({row.target,"write +0x"+native::hex_rva(row.write)+" "+row.condition});
                            }
                            return answer;
                        }
                        const auto matches=[&](const auto &row){return row.write==caller_value;};
                        const auto found=std::find_if(writes.begin(),writes.end(),matches);
                        if (found==writes.end()) return selection_error("no matching write at this transfer"+note);
                        if (std::find_if(std::next(found),writes.end(),matches)!=writes.end())
                            return selection_error("ambiguous write at this transfer"+note);
                        const auto target=native::hex_rva(found->target);
                        auto child=request;
                        child.location=target;
                        child.reader_entries={};
                        child.selected_reader=0;
                        auto result=query_image(image,path,child,limit,history,flow,eh,exceptions,index,lookup);
                        if (result.error.empty()) {
                            qualify_target(result,found->condition);
                            result.scope+=note;
                        }
                        return result;
                    }
                    auto describe=[&](const native::CallbackBinding &row,bool selected_target=false) {
                        if (row.table) {
                            auto items=std::to_string(row.item);
                            if (selected_target) {
                                for (const auto &other:rows)
                                    if (other.caller==row.caller && other.target==row.target && other.table==row.table &&
                                        other.factory==row.factory && other.record_arg==row.record_arg && other.item>row.item)
                                        items+=","+std::to_string(other.item);
                            }
                            return "if record passed at +0x"+native::hex_rva(row.caller)+" via "+ZydisRegisterGetString(row.record_arg)+
                                (items.find(',')==std::string::npos ? ", item " : ", any of items ")+items+
                                " reached, factory +0x"+native::hex_rva(row.factory)+
                                " vptr=+0x"+native::hex_rva(row.table)+" retained (Win64 ABI)";
                        }
                        if (row.record_arg!=ZYDIS_REGISTER_NONE)
                            return "if entry.rcx uses the record passed at +0x"+native::hex_rva(row.caller)+
                                   " via "+ZydisRegisterGetString(row.record_arg)+", fields retained (Win64 ABI)";
                        return "call +0x"+native::hex_rva(row.caller)+(row.optional ? " if reached" : "");
                    };
                    if (list_mappings) {
                        answer.scope="observed callback bindings at +0x"+native::hex_rva(*rva)+"; partial caller coverage";
                        for (const auto &row:std::span(rows).subspan(std::min<std::size_t>(skip,rows.size()))) {
                            if (answer.lines.size()==limit) {answer.limited=true;break;}
                            answer.lines.push_back({row.target,describe(row)});
                        }
                        return answer;
                    }
                    const auto found=std::find_if(rows.begin(),rows.end(),[&](const auto &row){
                        return row.target==caller_value;
                    });
                    if (found==rows.end()) return selection_error("no matching callback target at this transfer");
                    const auto target=native::hex_rva(found->target);
                    auto child=request;
                    child.location=target;
                    child.reader_entries={};
                    child.selected_reader=0;
                    auto result=query_image(image,path,child,limit,history,flow,eh,exceptions,index,lookup);
                    if (result.error.empty()) result.scope+="; callback at +0x"+native::hex_rva(*rva)+"; "+describe(*found,true);
                    return result;
                }
                const auto jump=native::hex_rva(cases.jump);
                if (cases.callback) {
                    const auto context="call +0x"+native::hex_rva(*rva)+" via +0x"+jump+
                        (cases.optional ? " if reached" : "");
                    if (list_mappings) {
                        answer.scope="callback targets for "+context;
                        for (const auto &row:std::span(cases.rows).subspan(std::min<std::size_t>(skip,cases.rows.size()))) {
                            if (answer.lines.size()==limit) {answer.limited=true;break;}
                            answer.lines.push_back({row.target,"callback"});
                        }
                        return answer;
                    }
                    const auto target=native::hex_rva(cases.rows.front().target);
                    auto child=request;
                    child.location=target;
                    child.reader_entries={};
                    child.selected_reader=0;
                    auto result=query_image(image,path,child,limit,history,flow,eh,exceptions,index,lookup);
                    if (result.error.empty()) result.scope+="; callback for "+context;
                    return result;
                }
                if (list_mappings) {
                    answer.scope="conditional inputs at +0x"+native::hex_rva(*rva)+" for jump +0x"+jump;
                    if (cases.partial) answer.scope+="; partial input domain";
                    const auto first=std::min<std::size_t>(skip,cases.rows.size());
                    const auto last=first+std::min<std::size_t>(limit,cases.rows.size()-first);
                    for (auto i=first;i<last;++i) {
                        const auto &row=cases.rows[i];
                        answer.lines.push_back({row.target,cases.selector+"=0x"+native::hex_rva(row.value)+
                                               " ["+std::to_string(row.index)+"]"});
                    }
                    answer.limited=last<cases.rows.size();
                    return answer;
                }
                const auto &choice=cases.rows.front();
                const auto target=native::hex_rva(choice.target);
                auto child=request;
                child.location=jump;
                child.from=target;
                child.reader_entries={};
                child.selected_reader=0;
                auto result=query_image(image,path,child,limit,history,flow,eh,exceptions,index,lookup);
                if (result.error.empty())
                    result.scope+="; if "+cases.selector+"=0x"+native::hex_rva(choice.value)+
                                  " at call +0x"+native::hex_rva(*rva);
                return result;
            }
            if (!case_index) return selection_error("mapping RVA outside image");
            const bool initial=map.storage && !map.storage->initial_condition.empty();
            auto matching_arm=[&](std::uint32_t vptr) {
                return !initial && map.storage && std::binary_search(map.storage->matches.begin(),map.storage->matches.end(),vptr);
            };
            auto append_binding=[&](std::string &label,std::uint32_t vptr) {
                if (initial) {
                    label+=" "+map.storage->initial_condition;
                    return;
                }
                if (map.writers || map.descriptors) return;
                const auto name=native::xref::vptr_name(image,vptr);
                if (!name.empty()) label+=" "+name;
                if (matching_arm(vptr)) label+=" ; match at +0x"+native::hex_rva(map.storage->guard);
                if (!map.storage || map.storage->stores.empty()) return;
                const auto &stores=map.storage->stores;
                auto it=std::lower_bound(stores.begin(),stores.end(),std::pair{vptr,std::uint32_t{0}});
                unsigned count=0;
                while (it!=stores.end() && it->first==vptr) {
                    if (count==3) {label+=", ...";break;}
                    label+=count++ ? ", +0x" : " ; field set +0x";
                    label+=native::hex_rva(it++->second);
                }
            };
            if (list_mappings) {
                answer.scope=initial ? "conditional targets by initial slot RVA, " :
                             map.writers ? "conditional targets by write RVA if retained, " :
                             map.descriptors ? "conditional targets by descriptor RVA if slots unchanged, " :
                             map.storage && !map.storage->matches.empty() ? "conditional paths by vptr RVA, " :
                                             "conditional targets by vptr RVA, ";
                answer.scope+=std::to_string(entries.size())+(entries.size()==1 ? " mapping" : " mappings");
                if (initial) answer.scope+=unresolved_target();
                if (map.local_elf) answer.scope+="; if bound to local ELF definitions";
                if (map.abi) answer.scope+="; assumes ABI register preservation";
                if (map.spill) answer.scope+="; if saved stack slot unchanged";
                for (auto [vptr,dest]:entries.subspan(std::min<std::size_t>(skip,entries.size()))) {
                    if (answer.lines.size()==limit) {answer.limited=true;break;}
                    auto label=std::string(initial ? "slot +0x" : map.writers ? "write +0x" : map.descriptors ? "descriptor +0x" : "vptr +0x")+native::hex_rva(vptr);
                    if (map.descriptors) {
                        const auto name=image.data_operand(vptr);
                        if (name.starts_with("&export:")) label+=" "+name.substr(8);
                    }
                    append_binding(label,vptr);
                    answer.lines.push_back({dest,std::move(label)});
                }
                return answer;
            }
            const auto it=std::lower_bound(entries.begin(),entries.end(),*case_index,
                                           [](auto row,auto key){return row.first<key;});
            if (it==entries.end() || it->first!=*case_index)
                return selection_error(initial ? "no matching initial slot at this transfer" :
                                       map.writers ? "no matching write at this transfer" :
                                       map.descriptors ? "no matching descriptor at this transfer" :
                                                        "no matching vptr at this transfer");
            // A match selects the inlined arm in this function. Only a
            // genuine dispatched method has a separate owner and extent.
            const auto target=native::hex_rva(it->second);
            const auto site=native::hex_rva(*rva);
            auto child=request;
            if (matching_arm(*case_index)) {
                child.location=site;
                child.from=target;
            } else child.location=target;
            child.reader_entries={};
            child.selected_reader=0;
            auto result=query_image(image,path,child,limit,history,flow,eh,exceptions,index,lookup);
            if (result.error.empty()) {
                if (initial) {
                    qualify_target(result,map.storage->initial_condition);
                } else if (map.writers) result.scope+="; if write +0x"+native::hex_rva(*case_index)+" retained";
                else result.scope+=std::string(map.descriptors ? "; if descriptor=+0x" : "; if vptr=+0x")+native::hex_rva(*case_index);
                append_binding(result.scope,*case_index);
                if (map.descriptors) result.scope+=" and slots unchanged";
                if (map.local_elf) result.scope+="; if bound to local ELF definitions";
                if (map.abi) result.scope+="; assumes ABI register preservation";
                if (map.spill) result.scope+="; if saved stack slot unchanged";
            }
            return result;
        }
        if (owner && mode!=NativeMode::Ghidra) handler=exception_key(image,*owner);
        const auto entry=selected->start;
        auto start = entry;
        auto end=selected->end;
        bool verified=true;
        bool abi_table=false;
        bool stack_case=false, alternate_case=false, external_default=false, separate_case=false, conditional=false, guarded_index=false, abi_index=false;
        bool closed_switch=false;
        std::uint32_t conditional_base=0;
        int abi_from=-1,replacement=-1;
        const bool primary=owner && primary_range(*owner,entry,end);
        if (handler && !case_index && from.empty()) {
            eh.at=*rva;
            eh.checked=true;
            // An exact GNU cleanup call can be shared by several pads.
            // Keep the primary range so the multi-root walk can check
            // ownership and exclude calls reached from the normal entry.
            const bool listed=end && request.direct_call_owner==((std::uint64_t(entry)<<32)|*end);
            const bool referenced=!call_selector && (request.direct_ref_target || listed) && mode==NativeMode::Explain &&
                (!image.symbols || image.is_elf()) && !skip && *rva!=entry;
            const bool cleanup=(call_selector || referenced) && !image.project && primary && exceptions.get(*owner).gnu_roots;
            if (referenced && cleanup) {
                // A calls page names physical sites. A regular xref can
                // include data, so first verify its E8 and destination.
                // Both routes must still pass the exact multi-root check.
                // Otherwise keep the ordinary page or original fragment.
                const auto bytes=image.at(*rva,true);
                const auto &paths=exceptions.get(*owner).paths;
                const bool matching=listed || (bytes.size()>=5 && bytes[0]==0xe8 && request.direct_ref_target &&
                    std::int64_t(*rva)+5+native::xref::detail::signed32(bytes.data()+1)==*request.direct_ref_target);
                if (matching && !paths.empty() && locations.unlisted(locations.position(*selected,*rva))) {
                    HandlerSite nested;
                    auto exact=query_image(image,path,request,limit,history,flow,nested,exceptions,index,lookup,true);
                    if (exact.cleanup_call) return exact;
                }
            }
            if (*rva!=entry && !(cleanup && call_selector)) {
                const auto &paths=exceptions.get(*owner);
                // A selected call inside a catch/SEH continuation needs
                // the same independently verified root as a body page.
                // GNU cleanups above retain their shared multi-root view.
                const bool page=primary && (body || mode==NativeMode::FunctionAssembly) &&
                    (!call_selector || paths.seh_roots || paths.msvc_roots);
                const auto ip=page ? locations.exception_page(*owner,paths,*rva,eh) :
                                     locations.exception_root(*owner,paths,*rva);
                if (ip) {
                    if (!page) eh.at=*ip;
                    start=*ip;
                    end=owner->end;
                }
            }
        }
        if (mode==NativeMode::Calls || (mode==NativeMode::FunctionAssembly && selected->large_assembly())) {
            if (!flow) flow.emplace(image);
            const auto *saved=history && start==entry ? history->decoded(*selected) : nullptr;
            if (mode!=NativeMode::Calls) {
                auto result=flow->assembly({start,end},limit,skip,saved);
                if (!result.error.empty()) check_truncated_entry(image,{start,end},result);
                return result;
            }
            const bool direct=request.direct_calls || direct_prefix;
            const native::ExceptionPaths *paths=nullptr;
            if (handler && primary && start==entry) {
                const auto &found=exceptions.get(*owner);
                if (found.gnu_roots && !found.paths.empty()) {
                    paths=&found;
                    handler=0; // This list supplies its own mixed-flow scope.
                }
            }
            auto calls=flow->calls({start,end},limit,skip,saved,direct,paths,request.terse_blocks);
            if (cold_calls && calls.error.empty()) calls.scope+="; function +0x"+native::hex_rva(start);
            if (!direct && !request.terse_blocks) calls.direct_call_owner=0;
            return calls;
        }
        if (body && (case_index || !from.empty())) {
            std::optional<std::uint32_t> at;
            if (case_index) {
                if (!flow) flow.emplace(image);
                const auto dest=flow->case_target(*selected,*rva,*case_index,answer.error);
                if (!dest && *rva==entry) {
                    if (const auto *states=flow->entry_states(*selected);states && (!states->jump || states->jump!=entry)) {
                        auto child=request;
                        child.reader_entries={};
                        child.selected_reader=0;
                        if (states->jump) {
                            const auto arm="0x"+native::hex_rva(states->jump)+"["+std::to_string(*case_index)+"]";
                            child.location=arm;
                            return query_image(image,path,child,limit,history,flow,eh,exceptions,index,lookup);
                        }
                        const auto arm=std::ranges::find(states->rows,*case_index,&NativeLine::state_value);
                        if (arm==states->rows.end()) return selection_error("state not among tested values");
                        const auto home="0x"+native::hex_rva(states->entry);
                        const auto first="0x"+native::hex_rva(arm->rva);
                        const auto condition="; if "+states->selector+"="+std::to_string(*case_index);
                        child.location=home;
                        child.from=first;
                        auto selected_arm=query_image(image,path,child,limit,history,flow,eh,exceptions,index,lookup);
                        if (selected_arm.error.empty()) selected_arm.scope+=condition;
                        return selected_arm;
                    }
                }
                if (!dest) return answer;
                at=dest->ip;
                alternate_case=dest->alternate_entry;
                closed_switch=dest->closed_switch;
                stack_case=dest->stack_candidate;
                separate_case=dest->separate;
                conditional=dest->conditional;
                guarded_index=dest->guarded_index;
                abi_index=dest->abi_index;
                abi_table=dest->abi_table;
                abi_from=dest->abi_from;
                replacement=dest->replacement;
                conditional_base=dest->conditional_base;
            } else at=image.resolve(from);
            if (!at || image.at(*at,true).empty())
                return address_error(image,from,"--from must point to executable bytes within the selected function range",at);
            const auto piece=image.runtime_piece(*at);
            // MinGW may put a switch default in a separate unwind entry.
            // Open only the advertised branch destination as a fragment.
            if (!case_index && selected->end && piece && piece->entry!=entry && piece->begin==*at) {
                if (!flow) flow.emplace(image);
                external_default=flow->switch_default(*selected,*at);
            }
            if (external_default || separate_case) {
                end.reset();
                handler=piece ? exception_key(image,*piece) : 0;
                if (handler) exceptions.get(*piece);
            } else if (const auto error=locations.fragment_error(*selected,*at,piece,verified,nearby)) {
                return selection_error(error+nearby.note());
            }
            if (!verified && piece && handler) {
                const auto &paths=exceptions.get(*piece);
                verified=paths.trusted() && std::any_of(paths.paths.begin(),paths.paths.end(),
                    [&](const auto &p){return p.entry==*at || p.resumes_at(*at);});
            }
            start = *at;
            if (handler) eh.at=start;
            if (piece) end = piece->end;
        }
        if (mode == NativeMode::Ghidra)
            return native::decompile(image, path, start, limit, skip);
        const native::FlowRange range{start,end};
        const bool whole=selected->end && start==entry && from.empty() && !case_index;
        if (whole && *rva==entry && mode==NativeMode::Explain && request.overview && !skip &&
            limit==default_native_limit && !call_selector && !request.direct_call_owner &&
            !request.direct_ref_target && !image.project && native::possible_resume(image,range)) {
            if (!flow) flow.emplace(image);
            if (const auto *states=flow->entry_states(range);states && states->overview) {
                // The overview has no single execution point at which to
                // attach handler ranges. They remain on the selected body.
                eh={};
                return states->page(image,limit,0,true);
            }
        }
        const native::FlowListing *listing=nullptr;
        if (whole && mode==NativeMode::Fields && flow && (image.is_elf() || range.large_assembly())) {
            listing=flow->body_listing(range,false);
            // Smaller PE bodies keep their existing operand walk. Only
            // borrow the graph when the field cache cannot hold the body.
            if (listing && !image.is_elf() && listing->ops.size()<=4096) listing=nullptr;
        }
        // A chained piece or a handler selected as a separate root has
        // its own body. Never attach the parent's call metadata to it.
        const bool primary_body=primary && end==selected->end;
        // A selected result also names a physical instruction in a verified
        // handler fragment. This grants navigation only, never the parent's
        // call metadata. A literal address still opens the fragment's head.
        const bool source=!call_selector && request.selected_instruction==*rva && *rva!=UINT32_MAX;
        const bool visible=body && end && from.empty() && !skip &&
            !case_index && verified && *rva>=start && *rva<*end;
        const bool hint=visible && ((source && (whole || (handler && primary_body && eh.checked))) ||
            (whole && (primary_body || (!handler && image.is_elf())) &&
             (request.direct_ref_target || (request.direct_call_owner &&
              request.direct_call_owner==((std::uint64_t(entry)<<32)|*end)))));
        const native::BodyFormat format{request.overview && from.empty() && !case_index,
                                        request.terse_blocks,call_selector || hint ? *rva : UINT32_MAX,
                                        request.direct_ref_target,call_selector,request.source_map,source && hint,request.split_blocks};
        const auto wide_body=[&] {
            const auto *paths=call_selector && handler && primary_body ? &exceptions.get(*owner) : nullptr;
            return flow->body(range,mode,limit,skip,format,paths);
        };
        if (whole && mode!=NativeMode::FunctionAssembly && mode!=NativeMode::Fields) {
            // A full rich probe would throw away the first 4096 operand
            // records on overflow. For likely multi-window bodies, build
            // the reusable listing first. Only reachable instructions count.
            const bool prepare=end && *end>start && *end-start>=5u*4096u;
            if (prepare && !flow) flow.emplace(image);
            if (flow) listing=flow->body_listing(range,prepare);
            if (listing && (listing->apx || listing->ops.size()>4096))
                return wide_body();
        }
        std::list<native::RecentFunction>::iterator slot;
        if (recent) slot=history->acquire(range,start!=entry,mode,whole && body && verified,
                                          whole && body && !listing);
        native::SelectedArm arm;
        if (closed_switch && start!=entry && end==selected->end && flow) {
            if (const auto *parent=flow->body_listing(*selected,false)) arm={parent,entry};
        }
        // Field observations share the cached function graph with body and
        // assembly queries. Attach the same landing edges before the first read.
        bool large=false;
        auto result=native::explain_function(image,start,end,mode,limit,skip,recent ? &*slot : nullptr,start!=entry,
                                              whole && mode!=NativeMode::Fields ? &large : nullptr,
                                              format,listing,
                                              history ? &history->helpers : nullptr,
                                              handler && owner && primary_range(*owner,start,end)
                                                  ? &exceptions.get(*owner) : nullptr,arm);
        if (large) {
            if (recent) {
                // A full-function listing replaces the bounded operand probe.
                slot->body.reset();
                slot->assembly_checkpoints.clear();
                slot->code.reset();
                recent->splice(recent->end(),*recent,slot);
            }
            if (!flow) flow.emplace(image);
            return mode==NativeMode::FunctionAssembly ? flow->assembly(range,limit,skip) : wide_body();
        }
        if (!result.error.empty()) check_truncated_entry(image,range,result);
        locations.qualify(result,verified,nearby);
        if (whole && body && *rva==entry && result.arm_site && !call_selector && !hint && !image.is_macho()) {
            if (!flow) flow.emplace(image);
            native::append_candidate_arms(image,*flow,range,result,limit,skip,request.source_map);
        }
        if (abi_table && result.error.empty()) result.scope+="; table base assumes Win64 ABI";
        if (conditional && result.error.empty())
            result.scope+=replacement>=0 ? "; raw slot "+std::to_string(*case_index)+", input remapped to index "+std::to_string(replacement)+" on decoded path" :
                          abi_from>=0 ? "; possible after index "+std::to_string(abi_from)+", assuming ABI register preservation" :
                          abi_index ? "; index recovered assuming ABI register preservation, other paths unresolved" :
                          guarded_index ? "; index within a guarded range, other paths unresolved" :
                                         "; conditional table evaluation, selector range unproven";
        if (conditional_base && result.error.empty()) result.scope+="; assumes table base +0x"+native::hex_rva(conditional_base);
        if (separate_case && result.error.empty()) result.scope+="; switch case outside primary range";
        if (external_default && result.error.empty()) result.scope+="; switch default in separate runtime function";
        if (stack_case && result.error.empty()) {
            native::qualify_stack_dispatch(result);
        } else if (alternate_case && result.error.empty()) result.scope+="; table target on verified path, other dispatch paths unresolved";
        if (recent) {
            // A caller may select an unverified starting byte. Only fragments
            // rooted at an established boundary can certify later requests.
            if (verified && !external_default && !separate_case && !conditional && !stack_case && result.error.empty()) {
                slot->verified_owner=handler && start!=entry ? range : *selected;
                if (!end && slot->code && !slot->code->overlap)
                    for (auto &line:result.lines) line.reader_entry=entry;
            }
            recent->splice(recent->begin(),*recent,slot);
        }
        return result;
    }
    answer.error = "unknown native query";
    return answer;
}
} // namespace

bool has_native_entry(std::span<const std::uint8_t> bytes) {
    const native::Image image(bytes);
    return image.pe.valid && image.has_entry() && (image.symbols || (image.pe.pe64 && image.pe.machine==0x8664)) &&
           !image.at(image.pe.entry_rva,true).empty();
}

NativeAnswer visit_native_session(const std::filesystem::path &path, NativeMode mode, const SessionVisitor &visitor,
                                  bool search_ignore_case,const std::filesystem::path &project,
                                  std::string_view module,std::string_view initial_location,bool legacy_text) {
    const MappedFile file(path);
    if (file.valid()) {
        native::DecoderScope session;
        const auto bytes=file.bytes();
        native::Image image(bytes,dump_query_selector(bytes,module,initial_location));
        image.legacy_text=legacy_text;
        if (!image.dump) image.input_path=&path;
        if (!module.empty() && !image.dump) return selection_error(image.pe.error);
        if (image.dump && mode==NativeMode::Ghidra)
            return selection_error("external backend requires a file image");
        const bool supported = image.pe.valid && (image.symbols || (image.pe.pe64 && image.pe.machine == 0x8664)) &&
                               image.pe.image_base <= UINT64_MAX - image.pe.image_size;
        const auto unsupported=[&]() {
            if ((image.dump || native::elf_magic(bytes) || native::macho_magic(bytes)) && !image.pe.error.empty())
                return selection_error(image.pe.error);
            return selection_error("native query requires an x86-64 PE, ELF or Mach-O image");
        };
        if (!supported && mode != NativeMode::Session && mode != NativeMode::Search && mode != NativeMode::SearchNext &&
            mode != NativeMode::Bytes) {
            return unsupported();
        }
        if (!project.empty()) {
            if (!supported) return unsupported();
            try { image.project=native::Project::read(project,image); }
            catch (const std::invalid_argument &error) {
                throw std::invalid_argument(std::string("project: ")+error.what());
            }
        }
        native::ReferenceIndex index;
        native::ExceptionCache exceptions(image);
        native::Catalog catalog(image);
        std::optional<search_detail::BlockIndex> search_index;
        std::optional<SessionSearch> strings;
        search_detail::SearchSelection selection;
        std::optional<search_detail::CapturedIndex> captured_index;
        std::unique_ptr<search_detail::CapturedSearch> captured;
        search_detail::SearchSelection::Range selected_bytes{};
        std::string region,needle;
        std::optional<NativeAnswer::Hit> pending_hit;
        std::size_t part=0;
        bool resume=false;
        std::optional<native::FlowSession> flow;
        FunctionHistory history;
        auto &recent=history.functions;
        std::optional<std::filesystem::path> cache;
        auto &reference_mutex=index.access;
        // Both entry points hold reference_mutex. Resolve the cache key
        // only on an explicit request for references or caller bindings.
        auto reference_cache=[&]() -> const std::filesystem::path & {
            if (!cache) {
                // Coverage counters are stored alongside the edges. Invalidate
                // older indexes even when a stronger proof keeps every target.
                std::string purpose="refs-v80-";
                purpose+=image.is_elf() && image.symbols->has_go_section ? "elf-go-switch" :
                         image.is_elf() ? "elf-switch" :
                         image.coff && image.coff->has_go_section ? "pe-go-switch" :
                         image.symbols ? "native-switch" : "switch";
                if (image.dump) purpose+=(image.windows ? ":dump-runs:" : ":dump:")+std::to_string(image.dump->base);
                else if (std::ranges::any_of(image.pe.sections,&PeSection::missing_raw_pointer))
                    purpose+=":missing-raw";
                const auto *layout=image.dump || image.symbols || image.coff ? nullptr : &image.pe;
                cache=native::cache_path(path,bytes.size(),purpose,native::CacheStamp::ImageContents,&file,layout);
            }
            return *cache;
        };
        const native::CallerLookup lookup=[&](std::uint32_t entry) {
            std::lock_guard lock(reference_mutex);
            return index.find(image,reference_cache(),entry,128,0);
        };
        auto annotate = [&](NativeAnswer &result,HandlerSite eh={},std::string_view subject={},bool point=false) {
            if (!result.error.empty()) return;
            if (image.project) image.project->annotate(result,subject.empty() ? std::nullopt : image.resolve(subject));
            if ((image.symbols && image.symbols->limited()) || (image.coff && image.coff->limited())) {
                if (!result.scope.empty()) result.scope += "; ";
                result.scope += "partial: metadata budget reached";
            }
            if (const auto handler=eh.handler;handler && !result.cleanup_call) {
                if (!result.scope.empty()) result.scope += "; ";
                std::string label;
                if (const auto at=eh.at ? eh.at : image.resolve(subject)) {
                    if (const auto owner=image.runtime_piece(*at); owner && exception_key(image,*owner)==handler) {
                        const auto &paths=exceptions.get(*owner);
                        const auto root=eh.checked ? std::nullopt : FunctionLocations{image,flow}.exception_root(*owner,paths,*at);
                        std::optional<std::uint32_t> row;
                        if (point && !root && result.lines.size()==1)
                            row=result.selected_call ? result.selected_call->rva : result.lines.front().rva;
                        if (eh.shared) {
                            if (eh.local_only) label=eh.via_jump ? "secondary path" : "EH path";
                            else label=eh.via_jump ? "shared secondary block" : "shared EH block";
                            if (paths.format.find("unverified")!=std::string::npos)
                                label+="; personality unverified";
                        } else if (eh.via_jump) label="via +0x"+native::hex_rva(*at);
                        else label=exception_label(paths,root.value_or(*at),owner->entry,row);
                    }
                }
                if (!label.empty()) {
                    result.scope+=label;
                    if (!legacy_text && !point && label.starts_with("normal flow; EH"))
                        result.scope+="; exception paths not traversed in normal view";
                }
                else {
                    result.scope+=image.is_elf() ? "unresolved ELF LSDA +0x" : "exception paths not traversed (handler +0x";
                    result.scope+=native::hex_rva(handler);
                    if (!image.is_elf()) result.scope+=')';
                }
            }
        };
        auto query=[&](NativeRequest request,NativeAnswer *caller) -> NativeAnswer {
            if (request.mode == NativeMode::Bytes) return raw_bytes(image, request.location, request.limit);
            if (request.mode == NativeMode::Search || request.mode == NativeMode::SearchNext) {
                const bool start=request.mode==NativeMode::Search;
                if (start) {
                    if (request.location.empty()) return selection_error("expected search text");
                    auto *area=captured_index ? captured_index->find(request.from) : nullptr;
                    if (!area && (selection.ranges.empty() || region!=request.from)) {
                        auto next=search_detail::search_selection(image,request.from);
                        if (!next.error.empty()) return selection_error(std::move(next.error));
                        if (!next.rvas.empty()) {
                            if (!captured_index) captured_index.emplace(*image.dump);
                            area=&captured_index->regions.try_emplace(std::string(request.from),std::move(next)).first->second;
                        } else {
                            selection=std::move(next);
                            region=request.from;
                        }
                    }
                    part=0;
                    if (area) {
                        captured=std::make_unique<search_detail::CapturedSearch>(*captured_index,*area,request.location,
                            search_ignore_case,search_index ? search_index->literal_bytes() : 0,
                            request.search_big_endian,request.search_little_endian);
                    } else {
                        captured.reset();
                        if (selection.ranges.size()>1) needle=request.location;
                    }
                    pending_hit.reset();
                    resume=false;
                } else if (!strings && !captured) return selection_error("search-next requires a previous search");
                NativeAnswer result;
                if (captured) {
                    result.native_hits=supported;
                    result.partial_search=captured->view.partial;
                    if (module.empty() && image.dump && image.dump->total>1) result.scope="partial: minidump main module only, select another with --module=NAME";
                    captured->page(result,image,request.limit);
                    if (request.hit_details) search_detail::describe_hits(image,result,&captured->view);
                    return result;
                }
                if (pending_hit) {
                    result.hits.push_back(*pending_hit);
                    pending_hit.reset();
                }
                // After a hit, fill this page across short fragments without
                // making a cold request wait for the rest of a large image.
                std::size_t remaining=1u<<20;
                while (part<selection.ranges.size()) {
                    const auto &range=selection.ranges[part];
                    const bool lookahead=selection.ranges.size()>1 && range.second<=remaining;
                    if (!result.hits.empty()) {
                        if (range.second>remaining) break;
                        remaining-=range.second;
                    }
                    const auto available=request.limit-static_cast<std::uint32_t>(result.hits.size());
                    if (!available && !lookahead) break;
                    if (!strings || range!=selected_bytes) {
                        selected_bytes=range;
                        if (!search_index && range.second>=search_detail::BlockIndex::min_file)
                            search_index.emplace(path,bytes.size(),&file);
                        if (!strings) strings.emplace(search_ignore_case);
                        strings->select_range(bytes.subspan(range.first,range.second),range.first,&file,
                                              search_index ? &*search_index : nullptr,
                                              SessionSearch::read_mode(range.second));
                    }
                    if (start && part==0) strings->encoding(request.search_big_endian,request.search_little_endian);
                    auto next=strings->query(start ? request.location : std::string_view(needle),
                                             available+unsigned(lookahead),resume,
                                             captured_index ? captured_index->literals.bytes() : 0);
                    if (!next.error.empty()) return next;
                    resume=next.limited;
                    if (!resume) ++part;
                    if (next.hits.size()>available) {
                        pending_hit=next.hits.back();
                        next.hits.pop_back();
                    }
                    if (result.hits.empty()) result.hits=std::move(next.hits);
                    else result.hits.insert(result.hits.end(),next.hits.begin(),next.hits.end());
                    if (resume || pending_hit) break;
                }
                result.limited=pending_hit || part<selection.ranges.size();
                result.native_hits=supported;
                result.partial_search=selection.partial;
                if (image.dump && image.dump->total>1 && module.empty()) result.scope="partial: minidump main module only, select another with --module=NAME";
                if (supported)
                    for (auto &hit:result.hits) hit.mapped=image.from_offset(hit.offset).has_value();
                if (request.hit_details) search_detail::describe_hits(image,result,&selection);
                return result;
            }
            if (!supported) return unsupported();
            if (request.mode==NativeMode::Functions || request.mode==NativeMode::Symbols ||
                request.mode==NativeMode::Exports || request.mode==NativeMode::Switches ||
                request.mode==NativeMode::Strings || request.mode==NativeMode::Imports ||
                request.mode==NativeMode::Sections || request.mode==NativeMode::FunctionSummary) {
                const bool refs=request.mode==NativeMode::Strings || request.sort==NativeSort::Refs;
                std::unique_lock guard(reference_mutex,std::defer_lock);
                if (refs) guard.lock();
                auto result=catalog.page(flow,request,refs ? &index : nullptr,&exceptions,
                                         refs ? reference_cache() : std::filesystem::path{});
                annotate(result);
                return result;
            }
            if (image.dump && request.mode==NativeMode::Ghidra)
                return selection_error("external backend requires a file image");
            if (image.sysv_abi()) {
                if (request.mode==NativeMode::Handlers && (!image.is_elf() ||
                    !image.symbols->load(image).has_elf_unwind))
                    return selection_error("handlers requires PE or ELF unwind metadata");
                if (request.mode==NativeMode::Ghidra) return selection_error("external backend requires the Win64 ABI");
            }
            const bool evidence=request.mode==NativeMode::Branch || request.mode==NativeMode::Origin;
            const bool batch=request.mode==NativeMode::FunctionAssembly &&
                (request.function_batch || request.location.find(',')!=std::string_view::npos);
            // A walk attached to @N is not a verified xref reader. For data
            // flow, use the same boundary and ABI checks as an explicit FROM.
            // A batch has no per-item context to carry over to the next page.
            std::string inferred_from;
            if (request.selected_reader && (batch || evidence || request.mode==NativeMode::Guards) &&
                !std::binary_search(request.reader_entries.begin(),request.reader_entries.end(),request.selected_reader)) {
                const auto at=static_cast<std::uint32_t>(request.selected_reader>>32);
                const auto start=static_cast<std::uint32_t>(request.selected_reader);
                if (!batch && request.from.empty() && !image.runtime_piece(at) && image.preceding_export(at)!=start) {
                    inferred_from="0x"+native::hex_rva(start);
                    request.from=inferred_from;
                }
                request.selected_reader=0;
            }
            auto resolve_range = [&](std::string_view text,HandlerSite &eh) -> std::optional<native::FlowRange> {
                const auto at = image.resolve(text);
                if (!at || image.at(*at, true).empty())
                    return {};
                const auto owner=image.runtime_piece(*at);
                if (owner) {
                    if (const auto key=exception_key(image,*owner)) {
                        eh.handler=key;
                        FunctionLocations locations{image,flow,&recent,&index,request.reader_entries,request.selected_reader,&exceptions};
                        const auto &paths=exceptions.get(*owner);
                        const auto ip=batch ? locations.exception_page(*owner,paths,*at,eh) :
                                              locations.exception_root(*owner,paths,*at);
                        if (ip)
                            return native::FlowRange{*ip,owner->end};
                    }
                    return native::FlowRange{owner->entry,owner->entry_end};
                }
                if (request.mode==NativeMode::FunctionAssembly)
                    return FunctionLocations{image,flow,&recent,&index,request.reader_entries,request.selected_reader}.select(*at,owner);
                return native::FlowRange{*at, {}};
            };
            if (batch) {
                if (!flow)
                    flow.emplace(image);
                auto list = request.location;
                std::vector<native::BatchFunction> functions;
                while (true) {
                    const auto comma = list.find(',');
                    const auto address = list.substr(0, comma);
                    HandlerSite context;
                    const auto range=resolve_range(address,context);
                    functions.push_back({std::string(address),range,context});
                    if (comma == list.npos)
                        break;
                    if (functions.size() == 4096) {
                        NativeAnswer error;
                        error.error = "function batch exceeds 4096 addresses";
                        return error;
                    }
                    list.remove_prefix(comma + 1);
                }
                auto result = flow->assembly_batch(functions, request.limit, request.skip);
                for (std::size_t i=0;i<result.functions.size();++i) {
                    auto &item=result.functions[i];
                    if (!item.error.empty()) {
                        if (functions[i].range) check_truncated_entry(image,*functions[i].range,item);
                        else {
                            auto message=code_address_issue(image,item.requested_address,image.resolve(item.requested_address));
                            if (!message.empty()) item.error=std::move(message);
                        }
                    }
                    annotate(item,functions[i].context,item.requested_address);
                }
                return result;
            }
            if (request.mode == NativeMode::Guards) {
                const auto target = image.resolve(request.location);
                if (target && request.from.empty() && !image.at(*target,true).empty()) {
                    const auto owner=image.runtime_piece(*target);
                    if (owner && exception_key(image,*owner)) {
                        FunctionLocations locations{image,flow,&recent,&index,{},0,&exceptions};
                        if (auto result=locations.secondary_evidence(*owner,&exceptions.get(*owner),*target,
                                request.mode,{},request.limit,request.skip,request.terse_blocks)) {
                            annotate(*result);
                            return std::move(*result);
                        }
                    }
                }
                HandlerSite scope;
                bool verified=true;
                native::InstructionNeighbors nearby;
                auto range = resolve_range(request.from.empty() ? request.location : request.from,scope);
                const auto handler=scope.handler;
                if (!target || !range || image.at(*target, true).empty()) {
                    return address_error(image,!target || request.from.empty() ? request.location : request.from,
                                         "invalid guards target or function start");
                }
                if (!request.from.empty()) {
                    const auto at = *image.resolve(request.from);
                    FunctionLocations locations{image,flow,&recent,&index,request.reader_entries,request.selected_reader};
                    const auto anchor=range->end ? std::optional{range->start} : locations.candidate(at);
                    verified=anchor==at;
                    if (anchor && at!=*anchor) {
                        const auto boundary=locations.position({*anchor,range->end},at,nullptr,&nearby);
                        if (boundary==native::InstructionPosition::Interior)
                            return selection_error("--from points inside a decoded instruction"+nearby.note());
                        verified=locations.known(boundary);
                    }
                    const auto dest = range->end ? image.function_home(*target) : std::nullopt;
                    const auto source=range->end ? image.function_home(at) : std::nullopt;
                    if (range->end ? !dest || dest!=source : *target < at) {
                        NativeAnswer error;
                        error.error = "target outside the requested function range";
                        return error;
                    }
                    range->start = at;
                    if (const auto piece=image.function_range(at)) range->end=piece->second;
                } else if (!range->end) {
                    if (const auto reader=index.reader_entry(*target,request.reader_entries,request.selected_reader)) range->start=*reader;
                    else if (const auto named=image.preceding_export(*target)) range->start=*named;
                    else if (image.has_entry() && image.pe.entry_rva<=*target && *target-image.pe.entry_rva<65536 &&
                             !image.at(image.pe.entry_rva,true).empty()) range->start=image.pe.entry_rva;
                    else {
                        NativeAnswer unknown;
                        unknown.scope = "function entry unavailable; incoming conditions unresolved";
                        annotate(unknown);
                        return unknown;
                    }
                }
                if (!flow)
                    flow.emplace(image);
                const auto *saved=verified ? history.decoded(*range) : nullptr;
                auto result = flow->guards(*range,*target,request.limit,request.skip,saved,request.terse_blocks,
                    graph_paths(image,*range,exceptions));
                if (result.lines.empty() && result.error.empty()) {
                    FunctionLocations locations{image,flow,&recent,&index,{},0,&exceptions};
                    if (auto side=locations.missing_point(*range,*target,request,handler,{},request.limit)) {
                        annotate(*side);
                        return std::move(*side);
                    }
                }
                FunctionLocations::qualify(result,verified,nearby);
                annotate(result,{handler},request.location);
                return result;
            }
            if (request.mode == NativeMode::References) {
                std::lock_guard lock(reference_mutex);
                auto result=reference_query(image,index,reference_cache(),request,mode==NativeMode::Session && request.describe_memory);
                index.publish_readers(result.reader_entries);
                annotate(result,{},request.location);
                return result;
            }
            HandlerSite eh;
            const bool explicit_call=request.mode==NativeMode::Explain &&
                (caller || request.location.starts_with("call:"));
            if (explicit_call && !caller) request.location.remove_prefix(5);
            // A one-row instruction handle should expose the same inputs as
            // call:PC. Tail transfers and non-call references still expose a
            // normal source row. Never promote a coincidental numeric PC.
            const bool point=!explicit_call && request.mode==NativeMode::Explain &&
                request.selected_instruction!=UINT32_MAX && request.limit==1 && !request.skip &&
                request.from.empty() && !image.project && image.resolve(request.location)==request.selected_instruction;
            ZydisDecodedInstruction instruction;
            bool call_selector=explicit_call || (point &&
                native::intel_decoder().read(image.at(request.selected_instruction,true),instruction,nullptr) &&
                instruction.mnemonic==ZYDIS_MNEMONIC_CALL);
            auto result = query_image(image,path,request,evidence ? UINT32_MAX : request.limit,mode==NativeMode::Session ? &history : nullptr,
                                      flow,eh,exceptions,index,lookup,call_selector);
            if (call_selector && request.from.empty() && result.error==native::no_call_row) {
                FunctionLocations locations{image,flow,&recent,&index,{},0,&exceptions};
                if (const auto at=image.resolve(request.location)) {
                    if (const auto owner=image.runtime_piece(*at))
                        if (auto side=locations.secondary_evidence(*owner,exception_key(image,*owner) ? &exceptions.get(*owner) : nullptr,
                                   *at,request.mode,{},request.limit,request.skip,request.terse_blocks,request.source_map)) {
                            result=std::move(*side);
                            eh={};
                        }
                }
            }
            if (!explicit_call && call_selector && result.error==native::no_call_row) {
                call_selector=false;
                eh={};
                result=query_image(image,path,request,request.limit,&history,flow,eh,exceptions,index,lookup);
            }
            // A caller may bring a physical row offset from the full view
            // to a folded body. Try that coordinate only on an empty page.
            if (!image.legacy_text && request.mode==NativeMode::Explain && request.skip && request.limit &&
                !call_selector && !evidence && request.from.empty() && result.error.empty() &&
                !result.limited && result.lines.empty()) {
                auto expanded=request;
                expanded.mode=NativeMode::Decompile;
                HandlerSite full_site;
                auto full=query_image(image,path,expanded,request.limit,nullptr,flow,full_site,exceptions,index,lookup);
                if (full.error.empty() && !full.lines.empty()) {
                    full.scope+="; compact rows exhausted, showing detail=full";
                    result=std::move(full);
                    eh=full_site;
                }
            }
            if (request.source_map && result.cleanup_call && result.lines.size()==1 && !result.lines.front().has_sources)
                native::map_assembly_row(result,result.lines.front().rva);
            if (caller && call_selector) {
                if (result.error==native::no_call_row) {
                    result={};
                    result.scope="instruction only";
                }
                // Exception labels for folded rows are attached to the
                // physical instruction before the result is annotated.
                result.selected_call=std::move(caller->selected_call);
            }
            if (evidence) {
                const auto total=result.lines.size();
                const auto first=std::min<std::size_t>(request.skip,total);
                const auto last=first+std::min<std::size_t>(request.limit,total-first);
                result.limited=last<total;
                result.lines.resize(last);
                result.lines.erase(result.lines.begin(),result.lines.begin()+first);
            }
            auto subject=request.location.substr(0,request.location.find(','));
            if (eh.handler && !request.from.empty()) subject=request.from;
            else if (eh.handler && subject.ends_with(']')) subject=subject.substr(0,subject.rfind('['));
            annotate(result,eh,subject,call_selector && request.terse_blocks && request.limit==1 && !request.skip);
            if ((request.mode==NativeMode::Explain || request.mode==NativeMode::Decompile) &&
                subject=="entry" && request.from.empty() && !request.skip && result.error.empty()) {
                const auto &roots=native::lifecycle_roots(image);
                constexpr std::size_t preview_limit=8; // Keep entry hints shorter than a normal page.
                std::size_t count=0;
                for (const auto &root:roots.entries) {
                    if (count==preview_limit) {
                        result.entry_hint+=", ... (see --header)";
                        break;
                    }
                    result.entry_hint+=count++ ? ", " : "lifecycle: ";
                    result.entry_hint+=native::lifecycle_source_name(root.source);
                    result.entry_hint+=" 0x"+native::hex_rva(root.rva);
                }
                if (!roots.complete) result.scope+="; incomplete lifecycle roots";
            }
            return result;
        };
        auto hit_query=[&](NativeRequest request) {
            // Resolve the instruction once for every code view. Keep
            // offsets used for bytes, linear listings and xrefs exact.
            auto address=request.location;
            const bool call=request.mode==NativeMode::Explain && address.starts_with("call:");
            if (call) address.remove_prefix(5);
            const auto comma=request.mode==NativeMode::Origin ? address.find(',') : address.npos;
            const auto operand=comma==address.npos ? std::string_view{} : address.substr(comma);
            address=address.substr(0,comma);
            const auto hit=request.captured_hit ? image.resolve(address) :
                image.resolve("off:"+std::string(address.substr(address.find(':')+1)));
            if (!hit) return address_error(image,address,"invalid or unmapped search offset");
            if (image.at(*hit,true).empty()) {
                if (!image.at(*hit).empty())
                    return selection_error("+0x"+native::hex_rva(*hit)+" is non-executable data");
                return selection_error("address has no file-backed executable bytes");
            }
            auto start=*hit;
            FunctionLocations locations{image,flow,&recent,&index,{},0,&exceptions};
            const auto home=image.function_home(start);
            const auto root=home ? std::optional{home->first} : locations.candidate(start);
            bool known=false;
            if (root) {
                const native::FlowRange range{*root,home ? std::optional{home->second} : std::nullopt};
                const auto pos=locations.position(range,*hit,&start);
                known=locations.known(pos) || pos==native::InstructionPosition::Interior;
            }
            if (!known && call) return native::no_call_page();
            const auto site="0x"+native::hex_rva(start);
            const auto where=(call ? "call:" : "")+site+std::string(operand);
            request.location=where;
            if (!call && request.from.empty() &&
                (request.mode==NativeMode::Explain || request.mode==NativeMode::Decompile))
                request.from=site;
            auto result=query(request,nullptr);
            if (result.error.empty()) {
                if (request.mode==NativeMode::Assembly) locations.qualify(result,known);
                if (start!=*hit) {
                    if (!result.scope.empty()) result.scope+="; ";
                    result.scope+="search hit +0x"+native::hex_rva(*hit)+" inside instruction";
                }
            }
            return result;
        };
        auto dispatch=[&](NativeRequest request) {
            if (supported && (request.mode==NativeMode::Explain || request.mode==NativeMode::Decompile) &&
                (request.location.starts_with("slice:") || request.location.starts_with("layout:"))) {
                if (image.is_macho()) {
                    NativeAnswer unsupported;
                    unsupported.error="slice and layout require Windows x64 PE or Linux x86-64 ELF";
                    return unsupported;
                }
                if (!flow) flow.emplace(image);
                if (request.location.starts_with("layout:"))
                    return native::discovery::layout_page(image,*flow,request,exceptions);
                return native::ir::program_slice(image,*flow,request,exceptions);
            }
            if (supported && (request.mode==NativeMode::Explain || request.mode==NativeMode::Decompile) &&
                request.location.starts_with("context:")) {
                if (!flow) flow.emplace(image);
                return native::discovery::context_page(image,*flow,request,exceptions,[&](const NativeRequest &part) {
                    return query(part,nullptr);
                });
            }
            if (supported && search_instruction(request.mode)) {
                auto address=request.location;
                if (request.mode==NativeMode::Explain && address.starts_with("call:")) address.remove_prefix(5);
                if (request.captured_hit || address.starts_with("str:") ||
                    address.starts_with("wstr:") || address.starts_with("bstr:")) return hit_query(request);
            }
            if (!supported || !request.selects_caller()) return query(request,nullptr);
            if (request.mode==NativeMode::Explain && !request.from.empty())
                return selection_error("caller: already selects a body page");
            auto address=request.location.substr(7);
            std::string_view operand;
            if (request.mode==NativeMode::Origin) {
                // Validate before starting a potentially expensive reverse
                // lookup. The final comma separates the physical operand.
                const auto split=address.rfind(',');
                if (split==address.npos || !split || !native::valid_origin_operand(address.substr(split+1)))
                    return selection_error("expected caller:ADDRESS[,N],OPERAND (rdx, xmm1.f64 or mem32[rsp+32])");
                operand=address.substr(split);
                address=address.substr(0,split);
            }
            auto refs=caller_instruction(image,index,reference_cache,address);
            if (!refs.selected_call) {
                annotate(refs);
                return refs;
            }
            auto site="rva:"+native::hex_rva(refs.selected_call->rva);
            site.append(operand);
            request.location=site;
            request.direct_ref_target=refs.direct_ref_target;
            // A row reference used as the destination has no ownership
            // relationship to the instruction which called it.
            request.direct_call_owner=request.selected_reader=0;
            request.reader_entries={};
            auto result=query(request,&refs);
            if (!result.selected_call) result.selected_call=std::move(refs.selected_call);
            result.caller_lookup=true;
            result.partial_xref=refs.partial_xref;
            return result;
        };
        return visitor([&](NativeRequest request) {
            native::DecoderScope decode;
            auto result=index.with_context(request.stop,[&] { return dispatch(request); },
                                           request.pending_xref,request.wait_for_xref);
            if (request.mode==NativeMode::Origin)
                for (auto &line:result.lines)
                    if (line.needs_array_bounds) line.text+=" [if in bounds]";
            return result;
        });
    }
    return selection_error(file.error());
}

NativeAnswer visit_native_queries(const std::filesystem::path &path, NativeMode mode, std::uint32_t limit,
                                  const std::string &from, std::uint32_t skip,
                                  const NativeVisitor &visitor) {
    return visit_native_session(path, mode, [&](const SessionLookup &lookup) {
        return visitor([&](std::string_view location) { return lookup({mode, location, limit, skip, from}); });
    });
}

NativeAnswer query_native_file(const std::filesystem::path &path, NativeMode mode, const std::string &location,
                               std::uint32_t limit, const std::string &from, std::uint32_t skip) {
    return visit_native_session(path,mode,[&](const SessionLookup &lookup) {
        return lookup({mode,location,limit,skip,from});
    },false,{},{},location);
}
} // namespace dfa
