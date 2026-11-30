#include "dfa/native_query.hpp"
#include "native_cache.hpp"
#include "native_decode.hpp"
#include "native_decompile.hpp"
#include "native_function.hpp"
#include "native_flow.hpp"
#include "search_blocks.hpp"
#include "session_search.hpp"
#include "native_local.hpp"
#include "native_member.hpp"
#include "native_refs.hpp"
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
std::optional<std::pair<std::uint32_t, std::uint32_t>> function_range(const native::Image &img, std::uint32_t rva) {
    // PE64 runtime function entries are sorted by begin RVA.
    const auto &ex = img.pe.exception;
    auto table = img.at(ex.rva);
    auto u32 = [&](std::size_t at) {
        std::uint32_t value;
        std::memcpy(&value, table.data() + at, sizeof(value));
        return value;
    };
    std::size_t lo = 0, hi = std::min<std::size_t>(ex.size, table.size()) / 12;
    while (lo < hi) {
        auto mid = lo + (hi - lo) / 2;
        if (u32(mid * 12) <= rva)
            lo = mid + 1;
        else
            hi = mid;
    }
    if (lo) {
        const auto row = (lo - 1) * 12;
        const auto begin = u32(row), end = u32(row + 4);
        if (begin <= rva && rva < end && end <= img.pe.image_size && !img.at(begin, true).empty())
            return std::pair{begin, end};
    }
    return {};
}

NativeAnswer assembly(const native::Image &image, std::uint32_t start, std::uint32_t limit) {
    NativeAnswer answer;
    auto bytes = image.at(start, true);
    if (bytes.empty()) {
        answer.error = "address has no file-backed executable bytes";
        return answer;
    }
    const auto &config = native::intel_decoder();
    std::uint32_t pos = start;
    while (!bytes.empty() && answer.lines.size() < limit) {
        ZydisDecodedInstruction instruction;
        ZydisDecodedOperand operands[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!config.read(bytes, instruction, operands)) {
            if (answer.lines.empty())
                answer.error = "invalid or truncated instruction";
            else
                answer.scope = "partial: invalid or truncated next instruction";
            return answer;
        }
        std::array<char, 256> text{};
        if (!ZYAN_SUCCESS(ZydisFormatterFormatInstruction(&config.formatter, &instruction, operands,
                                                          instruction.operand_count_visible, text.data(), text.size(),
                                                          image.pe.image_base + pos, nullptr))) {
            answer.error = "could not format instruction";
            return answer;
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
        if (category == ZYDIS_CATEGORY_RET || category == ZYDIS_CATEGORY_UNCOND_BR ||
            category == ZYDIS_CATEGORY_COND_BR || native::undefined_opcode(instruction.mnemonic) ||
            instruction.mnemonic == ZYDIS_MNEMONIC_INT3)
            return answer;
        if (instruction.length > UINT32_MAX - pos)
            return answer;
        pos += instruction.length;
        bytes = bytes.subspan(instruction.length);
    }
    answer.limited = !bytes.empty();
    if (answer.limited)
        answer.next_rva = pos;
    return answer;
}
NativeAnswer query_image(const native::Image &image, const std::filesystem::path &path, NativeMode mode,
                         std::string_view location, std::uint32_t limit, std::string_view from, std::uint32_t skip,
                         native::ReferenceIndex &index, const std::filesystem::path &cache, native::RecentFunction *recent) {
    NativeAnswer answer;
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
    std::optional<std::uint32_t> rva;
    if (mode == NativeMode::References && address.starts_with("dec:")) {
        address.remove_prefix(4);
        std::uint32_t value;
        const auto end = address.data() + address.size();
        const auto parsed = std::from_chars(address.data(), end, value, 10);
        if (parsed.ec == std::errc{} && parsed.ptr == end && value < image.pe.image_size) rva = value;
    } else {
        rva = image.resolve(address);
    }
    if (!rva) {
        answer.error = mode == NativeMode::References
            ? "invalid xref address (entry, hex RVA, dec:DECIMAL_RVA, va:HEX or off:HEX)"
            : "invalid or unmapped address (entry, hex RVA, va:HEX or off:HEX)";
        return answer;
    }
    if (mode == NativeMode::Branch || mode == NativeMode::Origin) {
        const auto containing = function_range(image, *rva);
        auto start = containing ? containing->first : *rva;
        if (!from.empty()) {
            const auto at = image.resolve(from);
            if (!at || *at > *rva || image.at(*at, true).empty()) {
                answer.error = "invalid --from code address";
                return answer;
            }
            start = *at;
        } else if (!containing && image.pe.entry_rva < *rva && *rva - image.pe.entry_rva < 65536) {
            start = image.pe.entry_rva;
        }
        return native::local_query(image, mode, start, *rva, reg, limit);
    }
    if (mode == NativeMode::References)
        return index.find(image, cache, *rva, limit, skip);
    if (mode == NativeMode::Assembly)
        return assembly(image, *rva, limit);
    if (mode == NativeMode::Explain || mode == NativeMode::Decompile || mode == NativeMode::FunctionAssembly ||
        mode == NativeMode::Ghidra) {
        const auto extent = function_range(image, *rva);
        const auto entry = extent ? extent->first : *rva;
        auto start = entry;
        if (mode == NativeMode::Explain && !from.empty()) {
            const auto at = image.resolve(from);
            const auto end = extent ? std::uint64_t(extent->second) : std::uint64_t(entry) + image.at(entry, true).size();
            if (!at || *at < entry || *at >= end || image.at(*at, true).empty()) {
                answer.error = "--from must point to executable bytes within the selected function range";
                return answer;
            }
            start = *at;
        }
        if (mode == NativeMode::Ghidra)
            return native::decompile(image, path, start, limit, skip);
        return native::explain_function(image, start, extent ? std::optional{extent->second} : std::nullopt, mode,
                                        limit, skip, recent, start != entry);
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
        if (!supported && mode != NativeMode::Session && mode != NativeMode::Search && mode != NativeMode::SearchNext) {
            err.error = "native query requires an x86-64 PE image";
            return err;
        }
        native::ReferenceIndex index;
        std::optional<search_detail::BlockIndex> search_index;
        std::optional<SessionSearch> strings;
        std::pair<std::size_t,std::size_t> selected_bytes{};
        std::optional<native::FlowSession> flow;
        // Two hot functions cover caller/callee navigation. Each entry is
        // independently capped by the 4096-instruction discovery budget.
        std::array<std::optional<native::RecentFunction>,2> recent;
        std::size_t active = 0;
        std::optional<std::filesystem::path> cache;
        std::string member_scope;
        if (member) {
            member_scope = "RVA within ZIP member " + std::to_string(*member);
            if (std::none_of(member_name.begin(), member_name.end(),
                             [](unsigned char c) { return c < 32 || c == 127; }))
                member_scope += " (" + std::string(member_name) + ")";
        }
        auto annotate = [&](NativeAnswer &result) {
            if (!member_scope.empty() && result.error.empty()) {
                if (!result.scope.empty())
                    result.scope += "; ";
                result.scope += member_scope;
            }
        };
        return visitor([&](const NativeRequest &request) {
            if (request.mode == NativeMode::Search || request.mode == NativeMode::SearchNext) {
                if (request.mode == NativeMode::Search) {
                    const auto range = search_range(image, request.from);
                    if (!range) {
                        NativeAnswer err;
                        err.error = "expected an unambiguous PE section or valid hex file range START..END";
                        return err;
                    }
                    if (!strings || *range != selected_bytes) {
                        selected_bytes = *range;
                        if (!search_index && range->second >= search_detail::BlockIndex::min_file) {
                            search_index.emplace(path, bytes.size(), member, crc);
                            search_index->load();
                        }
                        const auto *blocks = search_index && search_index->loaded() ? &*search_index : nullptr;
                        strings.emplace(bytes.subspan(range->first, range->second), gpu, search_ignore_case,
                                        range->first, mapping, blocks);
                    }
                }
                if (!strings) {
                    NativeAnswer err;
                    err.error = "search-next requires a previous search";
                    return err;
                }
                return strings->query(request.location, request.limit, request.mode == NativeMode::SearchNext);
            }
            if (!supported) {
                NativeAnswer result;
                result.error = "native query requires an x86-64 PE image";
                return result;
            }
            auto resolve_range = [&](std::string_view text) -> std::optional<native::FlowRange> {
                const auto at = image.resolve(text);
                if (!at || image.at(*at, true).empty())
                    return {};
                if (const auto r = function_range(image, *at))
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
                    functions.push_back({std::string(address), resolve_range(address)});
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
                if (member)
                    for (auto &item : result.functions)
                        annotate(item);
                return result;
            }
            if (request.mode == NativeMode::Guards) {
                const auto target = image.resolve(request.location);
                auto range = resolve_range(request.from.empty() ? request.location : request.from);
                if (!target || !range || image.at(*target, true).empty()) {
                    NativeAnswer error;
                    error.error = "invalid guards target or function start";
                    return error;
                }
                if (!request.from.empty()) {
                    range->start = *image.resolve(request.from);
                    if (*target < range->start || (range->end && *target >= *range->end)) {
                        NativeAnswer error;
                        error.error = "target outside the requested function range";
                        return error;
                    }
                } else if (!range->end && image.pe.entry_rva <= *target && *target - image.pe.entry_rva < 65536 &&
                           !image.at(image.pe.entry_rva, true).empty()) {
                    range->start = image.pe.entry_rva;
                } else if (!range->end) {
                    NativeAnswer unknown;
                    unknown.scope = "function entry unavailable; specify --from=ENTRY to locate incoming conditions";
                    annotate(unknown);
                    return unknown;
                }
                if (!flow)
                    flow.emplace(image, gpu);
                auto result = flow->guards(*range, *target, request.limit, request.skip);
                annotate(result);
                return result;
            }
            if (request.mode == NativeMode::References && !cache) {
                const auto purpose = member ? "refs-v6:zip:" + std::to_string(*member) + ":" + std::to_string(crc) : std::string("refs-v6");
                std::error_code ec;
                const auto size = member ? std::filesystem::file_size(path, ec) : bytes.size();
                cache = ec ? std::filesystem::path{} : native::cache_path(path, size, purpose);
            }
            native::RecentFunction *function = nullptr;
            if (mode == NativeMode::Session && (request.mode == NativeMode::Explain ||
                request.mode == NativeMode::FunctionAssembly || request.mode == NativeMode::Decompile)) {
                if (const auto at = image.resolve(request.location)) {
                    const auto extent = function_range(image,*at);
                    const auto start = request.mode == NativeMode::Explain && !request.from.empty()
                        ? image.resolve(request.from).value_or(*at) : (extent ? extent->first : *at);
                    if (!recent[active] || recent[active]->entry != start)
                        active ^= 1;
                    if (!recent[active])
                        recent[active].emplace();
                    function = &*recent[active];
                }
            }
            const std::filesystem::path empty;
            auto result = query_image(image, selected, request.mode, request.location, request.limit, request.from,
                                      request.skip, index, cache ? *cache : empty, function);
            annotate(result);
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
