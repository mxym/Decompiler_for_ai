#include "dfa/native_query.hpp"
#include "native_cache.hpp"
#include "native_decode.hpp"
#include "native_decompile.hpp"
#include "native_exception.hpp"
#include "native_function.hpp"
#include "native_flow.hpp"
#include "search_blocks.hpp"
#include "session_search.hpp"
#include "native_local.hpp"
#include "native_member.hpp"
#include "native_refs.hpp"
#include "native_xref_decode.hpp"
#include "dfa/mapped_file.hpp"
#include <algorithm>
#include <charconv>
#include <cstring>
extern "C" {
#include "Zydis.h"
}
#include <array>

namespace dfa {
namespace {
std::optional<std::pair<std::size_t, std::size_t>> search_range(const native::Image &image, std::string_view where) {
    if (where.empty())
        return std::pair{std::size_t(0), image.bytes.size()};
    const auto split = where.find("..");
    if (split != where.npos) {
        auto parse = [](std::string_view s, std::size_t &n) {
            if (s.starts_with("0x"))
                s.remove_prefix(2);
            const auto r = std::from_chars(s.data(), s.data() + s.size(), n, 16);
            return r.ec == std::errc{} && r.ptr == s.data() + s.size();
        };
        std::size_t lo, hi;
        if (parse(where.substr(0, split), lo) && parse(where.substr(split + 2), hi) && lo <= hi &&
            hi <= image.bytes.size())
            return std::pair{lo, hi - lo};
    } else if (image.pe.valid) {
        std::optional<std::pair<std::size_t,std::size_t>> selected;
        for (const auto &s : image.pe.sections)
            if (s.name == where && s.raw_offset <= image.bytes.size()) {
                if (selected) return {};
                const auto length = std::min(s.raw_size, s.vsize ? s.vsize : s.raw_size);
                selected = std::pair{std::size_t(s.raw_offset),
                                 std::min<std::size_t>(length, image.bytes.size() - s.raw_offset)};
            }
        return selected;
    }
    return {};
}
constexpr char hex_digits[] = "0123456789abcdef";
std::string byte_directive(std::uint8_t byte) {
    std::string line = "db 0x00";
    line[5] = hex_digits[byte >> 4];
    line[6] = hex_digits[byte & 15];
    return line;
}

void assembly_span(const native::Image &image, std::span<const std::uint8_t> bytes, std::uint32_t start,
                   std::uint32_t limit, bool linear, NativeAnswer &answer) {
    const auto &config = native::intel_decoder();
    std::uint32_t pos = start;
    while (!bytes.empty() && answer.lines.size() < limit) {
        ZydisDecodedInstruction instruction;
        ZydisDecodedOperand operands[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!config.read(bytes, instruction, operands)) {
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
        }
        answer.lines.push_back({pos, std::move(line)});
        const auto category = instruction.meta.category;
        if (!linear && (category == ZYDIS_CATEGORY_RET || category == ZYDIS_CATEGORY_UNCOND_BR ||
            category == ZYDIS_CATEGORY_COND_BR || native::undefined_opcode(instruction.mnemonic) ||
            instruction.mnemonic == ZYDIS_MNEMONIC_INT3))
            return;
        if (instruction.length > UINT32_MAX - pos)
            return;
        pos += instruction.length;
        bytes = bytes.subspan(instruction.length);
    }
    answer.limited = !bytes.empty();
    if (answer.limited)
        answer.next_rva = pos;
}

NativeAnswer selection_error(std::string message) {
    NativeAnswer answer;
    answer.error = std::move(message);
    return answer;
}

bool unique_mapping(const native::Image &image, std::uint32_t start, std::uint64_t end) {
    return std::count_if(image.pe.sections.begin(), image.pe.sections.end(), [&](const auto &s) {
        return s.rva < end && std::uint64_t(s.rva) + (s.vsize ? s.vsize : s.raw_size) > start;
    }) == 1;
}

// Resolve the exclusive endpoint relative to the selected mapping. A file
// offset at its end can simultaneously be the first byte of another section.
std::optional<std::uint32_t> mapped_end(const native::Image &image, std::string_view text,
                                       std::uint32_t start, std::span<const std::uint8_t> bytes) {
    const auto end = start + static_cast<std::uint32_t>(bytes.size());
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
    for (const auto &s : image.pe.sections) {
        if (all ? !(s.characteristics & 0x20000000u) : s.name != selection) continue;
        if (!all && named) return selection_error("ambiguous section name");
        named = true;
        if (s.raw_offset >= image.bytes.size() || s.rva >= image.pe.image_size) continue;
        const auto n = std::min<std::uint64_t>({s.vsize ? std::min(s.vsize,s.raw_size) : s.raw_size,
            image.bytes.size() - s.raw_offset, image.pe.image_size - s.rva});
        if (n) ranges.emplace_back(s.rva, static_cast<std::uint32_t>(s.rva + n));
    }
    NativeAnswer answer;
    answer.scope = "linear sweep; may include data or padding";
    if (!all && !named) {
        const auto split = selection.find("..");
        const auto start = image.resolve(selection.substr(0, split));
        if (!start) return selection_error("invalid linear assembly start");
        const auto bytes = image.at(*start);
        if (bytes.empty()) return selection_error("no file-backed bytes at start");
        auto end = *start + static_cast<std::uint32_t>(bytes.size());
        if (split != selection.npos) {
            const auto boundary = mapped_end(image,selection.substr(split+2),*start,bytes);
            if (!boundary)
                return selection_error("range must fit one file-backed section; END is exclusive");
            end = *boundary;
        } else if (const auto fn = image.function_range(*start)) {
            answer.scope += fn->second <= end ? "; to runtime-function end" : "; extent continues beyond file-backed bytes";
            end = std::min(end, fn->second);
        } else answer.scope += "; to section end";
        ranges.emplace_back(*start, end);
    }
    std::sort(ranges.begin(), ranges.end());
    if (ranges.empty()) return selection_error("no file-backed bytes in selection");
    for (std::size_t i = 0; i < ranges.size(); ++i) {
        const auto [lo, hi] = ranges[i];
        if (i && lo < ranges[i-1].second) return selection_error("overlapping section mappings");
        if (!unique_mapping(image,lo,hi) || image.at(lo).size() < hi-lo)
            return selection_error("ambiguous section mapping");
    }
    if (cursor && std::none_of(ranges.begin(), ranges.end(), [&](Range r){ return *cursor >= r.first && *cursor < r.second; }))
        return selection_error("cursor outside executable sections");
    for (const auto &[lo, hi] : ranges) {
        if (cursor && *cursor >= hi) continue;
        const auto start = cursor ? std::max(*cursor, lo) : lo;
        assembly_span(image, image.at(start).first(hi-start), start, limit, true, answer);
        if (answer.next_rva) {
            const auto addr = "0x" + native::hex_rva(*answer.next_rva);
            answer.next_address = all ? "all@" + addr : addr + "..0x" + native::hex_rva(hi);
            break;
        }
    }
    return answer;
}

NativeAnswer raw_bytes(const native::Image &image, std::string_view selection, std::uint32_t limit) {
    const auto split = selection.find("..");
    auto head = selection.substr(0, split);
    const bool file = head.starts_with("off:") || head.starts_with("str:") || head.starts_with("wstr:");
    const auto start = file ? native::Image::number(head.substr(head.find(':') + 1))
                            : std::optional<std::uint64_t>{image.resolve(head)};
    if (!start || (file && *start >= image.bytes.size())) return selection_error("unmapped byte address");
    auto bytes = file ? image.bytes.subspan(static_cast<std::size_t>(*start))
                      : image.at(static_cast<std::uint32_t>(*start));
    if (bytes.empty()) return selection_error("no file-backed bytes at address");
    const auto end = *start + bytes.size();
    auto stop = end;
    if (split != selection.npos) {
        auto tail = selection.substr(split + 2);
        std::optional<std::uint64_t> n;
        if (file) n = native::Image::number(tail.starts_with("off:") ? tail.substr(4) : tail);
        else n = mapped_end(image,tail,static_cast<std::uint32_t>(*start),bytes);
        if (!n || *n <= *start || *n > end) return selection_error("invalid byte range; END is exclusive");
        stop = *n;
    }
    const auto count = static_cast<std::size_t>(std::min<std::uint64_t>(stop - *start, limit));
    if (!file && !unique_mapping(image,static_cast<std::uint32_t>(*start),*start+count))
        return selection_error("ambiguous section mapping at byte address");
    NativeAnswer answer;
    answer.byte_dump.reserve(count * 3);
    for (auto byte : bytes.first(count)) {
        if (!answer.byte_dump.empty()) answer.byte_dump += ' ';
        answer.byte_dump += hex_digits[byte >> 4];
        answer.byte_dump += hex_digits[byte & 15];
    }
    if (*start + count < stop) {
        answer.limited = true;
        const std::string prefix = file ? "off:0x" : "0x";
        answer.next_address = prefix + native::hex_rva(*start + count) + ".." + prefix + native::hex_rva(stop);
    }
    return answer;
}
std::string memory_access(const native::Image &image,std::uint32_t ip,std::uint32_t target,
                          const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
    if (ins.meta.category==ZYDIS_CATEGORY_PREFETCH || ins.meta.category==ZYDIS_CATEGORY_PREFETCHWT1 ||
        ins.mnemonic==ZYDIS_MNEMONIC_CLFLUSH || ins.mnemonic==ZYDIS_MNEMONIC_CLFLUSHOPT ||
        ins.mnemonic==ZYDIS_MNEMONIC_CLWB) return {};
    for (unsigned i=0;i<ins.operand_count_visible;++i) {
        const auto &v=ops[i];
        if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
            native::xref::static_address(image,ip,ins,v)!=target) continue;
        // A register bit index is signed and can select a different word on
        // either side of the encoded address. Only the base is a direct xref.
        if ((ins.mnemonic==ZYDIS_MNEMONIC_BT || ins.mnemonic==ZYDIS_MNEMONIC_BTS ||
             ins.mnemonic==ZYDIS_MNEMONIC_BTR || ins.mnemonic==ZYDIS_MNEMONIC_BTC) &&
            i==0 && ins.operand_count_visible==2 && ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER)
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
                             const std::filesystem::path &cache, const NativeRequest &request) {
    const auto address=request.location;
    if (address=="entry" && !image.pe.entry_rva) return selection_error("image header declares no entry point");
    const bool wide=address.starts_with("wstr:");
    const bool string_hit=wide || address.starts_with("str:");
    const auto rva=string_hit ? image.resolve("off:"+std::string(address.substr(wide ? 5 : 4))) : image.resolve(address);
    if (!rva) return selection_error("invalid xref address (entry, hex RVA, dec:DECIMAL_RVA, va:HEX or off:HEX)");
    const auto limit=request.limit, skip=request.skip;
    const bool describe_memory=request.describe_memory;
    if (string_hit) return index.string_uses(image,cache,*rva,wide,limit,skip);
    auto result = index.find(image, cache, *rva, limit, skip);
    if (std::any_of(result.lines.begin(),result.lines.end(),[](const auto &l){ return l.text == "memory"; }) &&
        (describe_memory || !image.import_slot_name(*rva).empty())) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand operands[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        for (auto &line : result.lines) {
            if (line.text != "memory" || !native::intel_decoder().read(image.at(line.rva,true),ins,operands) ||
                !ins.operand_count_visible) continue;
            auto name = native::import_target(image,line.rva,ins,operands[0]);
            if (!name.empty()) line.text = (ins.mnemonic == ZYDIS_MNEMONIC_CALL ? "call " : "jmp ") + name;
            else if (describe_memory) {
                auto action=memory_access(image,line.rva,*rva,ins,operands);
                if (!action.empty()) line.text=std::move(action);
            }
        }
    }
    return result;
}

NativeAnswer query_image(const native::Image &image, const std::filesystem::path &path, NativeMode mode,
                         std::string_view location, std::uint32_t limit, std::string_view from, std::uint32_t skip,
                         native::RecentFunction *recent,
                         std::optional<native::FlowSession> &flow, GpuMode gpu,
                         std::uint32_t &handler,native::ExceptionCache &exceptions) {
    NativeAnswer answer;
    if (mode == NativeMode::LinearAssembly) return linear_assembly(image, location, limit);
    std::string_view address = location, reg;
    if (mode == NativeMode::Origin) {
        const auto split = address.find(',');
        if (split == address.npos) {
            answer.error = "expected --origin=LOCATION,REGISTER";
            return answer;
        }
        reg = address.substr(split + 1);
        address = address.substr(0, split);
    }
    if (address == "entry" && !image.pe.entry_rva) {
        answer.error = "image header declares no entry point";
        return answer;
    }
    const auto rva=image.resolve(address);
    if (!rva) return selection_error("invalid or unmapped address (entry, hex RVA, va:HEX or off:HEX)");
    if (mode==NativeMode::Handlers) {
        if (image.at(*rva,true).empty()) return selection_error("address has no executable file bytes");
        if (auto fn=image.runtime_piece(*rva)) return exceptions.get(image,*fn).page(limit,skip);
        answer.scope="no PE unwind entry";
        return answer;
    }
    if (mode == NativeMode::Branch || mode == NativeMode::Origin) {
        const auto containing = image.function_home(*rva,&handler);
        const auto named=containing ? std::nullopt : image.preceding_export(*rva);
        auto start = containing ? containing->first : named.value_or(*rva);
        if (!from.empty()) {
            const auto at = image.resolve(from);
            const auto source = at ? image.function_home(*at) : std::nullopt;
            if (!at || image.at(*at, true).empty() || (*at > *rva && (!source || source != containing))) {
                answer.error = "invalid --from code address";
                return answer;
            }
            if (source && *at!=source->first) {
                if (!flow) flow.emplace(image,gpu);
                if (flow->inside_instruction({source->first,source->second},*at))
                    return selection_error("--from points inside a decoded instruction");
            }
            start = *at;
        } else if (!containing && !named && image.pe.entry_rva && image.pe.entry_rva < *rva &&
                   *rva - image.pe.entry_rva < 65536) {
            start = image.pe.entry_rva;
        }
        const bool entry = (containing && containing->first == start) || named==start;
        const auto region = from.empty() ? containing : image.function_range(start);
        const auto range = native::FlowRange{start,region ? std::optional{region->second} : std::nullopt};
        if (!from.empty() || named || containing || (mode==NativeMode::Branch && start!=*rva)) {
            if (!flow) flow.emplace(image,gpu);
            auto result=flow->local(range,*rva,mode,reg,limit,entry);
            if (mode==NativeMode::Branch && result.lines.empty() && result.error.empty()) {
                auto instruction=native::local_query(image,mode,*rva,*rva,reg,limit);
                instruction.scope=std::move(result.scope);
                result=std::move(instruction);
            }
            if (named && from.empty() && result.error.empty()) {
                if (!result.scope.empty()) result.scope+="; ";
                result.scope+="inferred entry from export +0x"+native::hex_rva(*named);
            }
            return result;
        }
        auto local = native::local_query(image, mode, start, *rva, reg, limit);
        if (!local.error.empty() || local.limited || (mode == NativeMode::Branch && local.lines.size() > 1) ||
            (mode == NativeMode::Origin && local.scope.find("unresolved") == std::string::npos)) return local;
        if (!containing && from.empty() && start == *rva) return local;
        if (!flow) flow.emplace(image,gpu);
        auto proved = flow->local(range,*rva,mode,reg,limit,entry);
        if (proved.error.empty() && proved.lines.empty() && !local.lines.empty()) {
            local.scope=std::move(proved.scope);
            return local;
        }
        return proved;
    }
    if (mode == NativeMode::Assembly) {
        const auto bytes = image.at(*rva, true);
        if (bytes.empty()) return selection_error("address has no file-backed executable bytes");
        assembly_span(image,bytes,*rva,limit,false,answer);
        return answer;
    }
    if (mode == NativeMode::Explain || mode == NativeMode::Decompile || mode == NativeMode::FunctionAssembly ||
        mode == NativeMode::Ghidra) {
        const auto owner=image.runtime_piece(*rva);
        const auto extent=owner ? std::optional{std::pair{owner->entry,owner->entry_end}} : std::nullopt;
        if (owner && mode!=NativeMode::Ghidra && owner->handler && !image.at(owner->handler,true).empty())
            handler=owner->handler;
        const auto entry = extent ? extent->first : *rva;
        if (mode==NativeMode::FunctionAssembly && extent) {
            const native::FlowRange range{entry,extent->second};
            if (range.large_assembly()) {
                if (!flow) flow.emplace(image,gpu);
                return flow->assembly(range,limit,skip);
            }
        }
        auto start = entry;
        auto end = extent ? std::optional{extent->second} : std::nullopt;
        const bool body=mode==NativeMode::Explain || mode==NativeMode::Decompile;
        if (body && handler) {
            const auto &paths=exceptions.get(image,*owner).paths;
            if (from.empty() && std::any_of(paths.begin(),paths.end(),[&](const auto &p){return p.entry==*rva;})) {
                start=*rva;
                end=owner->end;
            }
        }
        if ((mode == NativeMode::Explain || mode == NativeMode::Decompile) && !from.empty()) {
            const auto at = image.resolve(from);
            const auto piece = at && extent ? image.runtime_piece(*at) : std::nullopt;
            if (!at || image.at(*at, true).empty() ||
                (extent ? !piece || piece->entry != entry : *at < entry || *at-entry >= image.at(entry,true).size())) {
                answer.error = "--from must point to executable bytes within the selected function range";
                return answer;
            }
            start = *at;
            if (piece) end = piece->end;
            if (extent && start!=entry) {
                if (!flow) flow.emplace(image,gpu);
                if (flow->inside_instruction({entry,extent->second},start))
                    return selection_error("--from points inside a decoded instruction");
            }
        }
        if (mode == NativeMode::Ghidra)
            return native::decompile(image, path, start, limit, skip);
        const native::FlowRange range{start,end};
        const bool whole=extent && start==entry && from.empty();
        if (whole && mode!=NativeMode::FunctionAssembly && flow && flow->has_large_body(range))
            return flow->body(range,mode,limit,skip);
        bool large=false;
        auto result=native::explain_function(image,start,end,mode,limit,skip,recent,start!=entry,whole ? &large : nullptr);
        if (large) {
            if (!flow) flow.emplace(image,gpu);
            return mode==NativeMode::FunctionAssembly ? flow->assembly(range,limit,skip) : flow->body(range,mode,limit,skip);
        }
        return result;
    }
    answer.error = "unknown native query";
    return answer;
}
} // namespace

NativeAnswer visit_native_session(const std::filesystem::path &path, std::optional<std::uint32_t> member,
                                  NativeMode mode, const SessionVisitor &visitor, std::uint64_t inflate_limit,
                                  GpuMode gpu, bool search_ignore_case) {
    auto visit_bytes = [&](std::span<const std::uint8_t> bytes, const std::filesystem::path &selected,std::uint32_t crc,
                           std::string_view member_name,const MappedFile *mapping) {
        NativeAnswer err;
        const native::Image image(bytes);
        const bool supported = image.pe.valid && image.pe.pe64 && image.pe.machine == 0x8664 &&
                               image.pe.image_base <= UINT64_MAX - image.pe.image_size;
        if (!supported && mode != NativeMode::Session && mode != NativeMode::Search && mode != NativeMode::SearchNext &&
            mode != NativeMode::Bytes) {
            err.error = "native query requires an x86-64 PE image";
            return err;
        }
        native::ReferenceIndex index;
        native::ExceptionCache exceptions;
        std::optional<search_detail::BlockIndex> search_index;
        std::optional<SessionSearch> strings;
        std::pair<std::size_t,std::size_t> selected_bytes{};
        std::optional<native::FlowSession> flow;
        // Two hot functions cover caller/callee navigation. Each entry is
        // independently capped by the 4096-instruction discovery budget.
        std::array<std::optional<native::RecentFunction>,2> recent;
        std::size_t active = 0;
        std::optional<std::filesystem::path> cache;
        std::mutex reference_mutex;
        // Stored members are views of the archive. An inflated member has its
        // own materialized file and a CRC-qualified archive cache key.
        const auto *cache_source = selected == path ? mapping : nullptr;
        std::string member_scope;
        if (member) {
            member_scope = "RVA within ZIP member " + std::to_string(*member);
            if (std::none_of(member_name.begin(), member_name.end(),
                             [](unsigned char c) { return c < 32 || c == 127; }))
                member_scope += " (" + std::string(member_name) + ")";
        }
        auto annotate = [&](NativeAnswer &result,std::uint32_t handler=0) {
            if (!result.error.empty()) return;
            if (handler) {
                if (!result.scope.empty()) result.scope += "; ";
                result.scope += "exception paths not traversed (handler +0x"+native::hex_rva(handler)+")";
            }
            if (!member_scope.empty()) {
                if (!result.scope.empty())
                    result.scope += "; ";
                result.scope += member_scope;
            }
        };
        return visitor([&](const NativeRequest &request) {
            if (request.mode == NativeMode::Bytes) return raw_bytes(image, request.location, request.limit);
            if (request.mode == NativeMode::Search || request.mode == NativeMode::SearchNext) {
                if (request.mode == NativeMode::Search) {
                    const auto range = search_range(image, request.from);
                    if (!range) {
                        NativeAnswer err;
                        err.error = "expected an unambiguous PE section or valid hex file range START..END";
                        return err;
                    }
                    if (request.location.empty()) return selection_error("expected search text");
                    if (!strings || *range != selected_bytes) {
                        selected_bytes = *range;
                        if (!search_index && range->second >= search_detail::BlockIndex::min_file) {
                            search_index.emplace(path, bytes.size(), member, crc, cache_source);
                            search_index->load();
                        }
                        const auto *blocks = search_index && search_index->loaded() ? &*search_index : nullptr;
                        if (!strings) strings.emplace(gpu,search_ignore_case);
                        strings->select_range(bytes.subspan(range->first,range->second),range->first,mapping,blocks);
                    }
                }
                if (!strings) {
                    NativeAnswer err;
                    err.error = "search-next requires a previous search";
                    return err;
                }
                auto result = strings->query(request.location, request.limit, request.mode == NativeMode::SearchNext);
                result.native_hits = supported;
                if (supported)
                    for (auto &hit : result.hits) hit.mapped = image.from_offset(hit.offset).has_value();
                return result;
            }
            if (!supported) {
                NativeAnswer result;
                result.error = "native query requires an x86-64 PE image";
                return result;
            }
            auto resolve_range = [&](std::string_view text,std::uint32_t &handler) -> std::optional<native::FlowRange> {
                const auto at = image.resolve(text);
                if (!at || image.at(*at, true).empty())
                    return {};
                if (const auto r = image.function_home(*at,&handler))
                    return native::FlowRange{r->first, r->second};
                return native::FlowRange{*at, {}};
            };
            if (request.mode == NativeMode::FunctionAssembly && request.location.find(',') != std::string_view::npos) {
                if (!flow)
                    flow.emplace(image, gpu);
                auto list = request.location;
                std::vector<native::BatchFunction> functions;
                while (true) {
                    const auto comma = list.find(',');
                    const auto address = list.substr(0, comma);
                    std::uint32_t handler=0;
                    const auto range=resolve_range(address,handler);
                    functions.push_back({std::string(address),range,handler});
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
                for (std::size_t i=0;i<result.functions.size();++i)
                    annotate(result.functions[i],functions[i].handler);
                return result;
            }
            if (request.mode == NativeMode::Guards) {
                const auto target = image.resolve(request.location);
                std::uint32_t handler=0;
                auto range = resolve_range(request.from.empty() ? request.location : request.from,handler);
                if (!target || !range || image.at(*target, true).empty()) {
                    NativeAnswer error;
                    error.error = "invalid guards target or function start";
                    return error;
                }
                if (!request.from.empty()) {
                    const auto at = *image.resolve(request.from);
                    const auto dest = range->end ? image.function_home(*target) : std::nullopt;
                    if (range->end ? !dest || dest->first != range->start : *target < at) {
                        NativeAnswer error;
                        error.error = "target outside the requested function range";
                        return error;
                    }
                    if (range->end && at!=range->start) {
                        if (!flow) flow.emplace(image,gpu);
                        if (flow->inside_instruction(*range,at))
                            return selection_error("--from points inside a decoded instruction");
                    }
                    range->start = at;
                    if (const auto piece=image.function_range(at)) range->end=piece->second;
                } else if (!range->end) {
                    if (const auto named=image.preceding_export(*target)) range->start=*named;
                    else if (image.pe.entry_rva && image.pe.entry_rva<=*target && *target-image.pe.entry_rva<65536 &&
                             !image.at(image.pe.entry_rva,true).empty()) range->start=image.pe.entry_rva;
                    else {
                        NativeAnswer unknown;
                        unknown.scope = "function entry unavailable; incoming conditions unresolved";
                        annotate(unknown);
                        return unknown;
                    }
                }
                if (!flow)
                    flow.emplace(image, gpu);
                auto result = flow->guards(*range, *target, request.limit, request.skip);
                annotate(result,handler);
                return result;
            }
            if (request.mode == NativeMode::References) {
                std::lock_guard lock(reference_mutex);
                if (!cache) {
                    const auto purpose=member ? "refs-v15-flags:zip:"+std::to_string(*member)+":"+std::to_string(crc) : std::string("refs-v15-flags");
                    std::error_code ec;
                    const auto size=cache_source ? cache_source->size() : member ? std::filesystem::file_size(path,ec) : bytes.size();
                    cache=ec ? std::filesystem::path{} : native::cache_path(path,size,purpose,native::CacheStamp::FileIdentity,cache_source);
                }
                auto result=reference_query(image,index,*cache,request);
                annotate(result);
                return result;
            }
            native::RecentFunction *function = nullptr;
            if (mode == NativeMode::Session && (request.mode == NativeMode::Explain ||
                request.mode == NativeMode::FunctionAssembly || request.mode == NativeMode::Decompile)) {
                if (const auto at = image.resolve(request.location)) {
                    const auto extent = image.function_home(*at);
                    const auto start = request.mode != NativeMode::FunctionAssembly && !request.from.empty()
                        ? image.resolve(request.from).value_or(*at) : (extent ? extent->first : *at);
                    if (!recent[active] || recent[active]->entry != start)
                        active ^= 1;
                    if (!recent[active])
                        recent[active].emplace();
                    function = &*recent[active];
                }
            }
            const bool evidence=request.mode==NativeMode::Branch || request.mode==NativeMode::Origin;
            std::uint32_t handler=0;
            auto result = query_image(image, selected, request.mode, request.location, evidence ? UINT32_MAX : request.limit,
                                      request.from,request.skip,function,flow,gpu,handler,exceptions);
            if (evidence) {
                const auto total=result.lines.size();
                const auto first=std::min<std::size_t>(request.skip,total);
                const auto last=first+std::min<std::size_t>(request.limit,total-first);
                result.limited=last<total;
                result.lines.resize(last);
                result.lines.erase(result.lines.begin(),result.lines.begin()+first);
            }
            annotate(result,handler);
            if (handler && result.error.empty() && (request.mode==NativeMode::Explain || request.mode==NativeMode::Decompile) &&
                !exceptions.paths.paths.empty()) {
                const auto &paths=exceptions.paths;
                const auto &first=paths.paths.front();
                result.scope+="; "+first.kind+" +0x"+native::hex_rva(first.entry);
                if (paths.format.find("unverified")!=std::string::npos) result.scope+=" (layout only)";
                if (paths.paths.size()>1) result.scope+=" and "+std::to_string(paths.paths.size()-1)+" more";
            }
            return result;
        });
    };
    auto visit_file = [&](const std::filesystem::path &selected,const native::StoredMember *member_view,
                          std::uint32_t crc,std::string_view member_name) {
        if (member_view) return visit_bytes(member_view->bytes,selected,crc,member_name,&member_view->archive);
        MappedFile file(selected);
        if (file.valid())
            return visit_bytes(file.bytes(), selected,crc,member_name,&file);
        NativeAnswer err;
        err.error = file.error();
        return err;
    };
    if (member)
        return native::with_zip_member(path, *member, inflate_limit, mode != NativeMode::Ghidra, visit_file);
    return visit_file(path,{},0,{});
}

NativeAnswer visit_native_queries(const std::filesystem::path &path, std::optional<std::uint32_t> member,
                                  NativeMode mode, std::uint32_t limit, const std::string &from, std::uint32_t skip,
                                  const NativeVisitor &visitor) {
    return visit_native_session(path, member, mode, [&](const SessionLookup &lookup) {
        return visitor([&](std::string_view location) { return lookup({mode, location, limit, skip, from}); });
    });
}

NativeAnswer query_native_file(const std::filesystem::path &path, NativeMode mode, const std::string &location,
                               std::uint32_t limit, const std::string &from, std::uint32_t skip) {
    return visit_native_queries(path, {}, mode, limit, from, skip,
                                [&](const NativeLookup &lookup) { return lookup(location); });
}
namespace native {
NativeAnswer query_zip_member(const std::filesystem::path &path, std::uint32_t member, NativeMode mode,
                              const std::string &location, std::uint32_t limit, const std::string &from,
                              std::uint32_t skip) {
    return visit_native_queries(path, member, mode, limit, from, skip,
                                [&](const NativeLookup &lookup) { return lookup(location); });
}
} // namespace native
} // namespace dfa
