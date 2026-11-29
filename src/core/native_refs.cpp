#include "native_refs.hpp"
#include "native_xref_step.hpp"
#include "native_xref_visited.hpp"
#include "native_xref_indirect.hpp"
#include "dfa/mapped_file.hpp"
#include "dfa/sha256.hpp"
extern "C" {
#include "Zydis.h"
}
#include <array>
#include <bit>
#include <cstring>
#include <memory>
#include <utility>

namespace dfa::native {
namespace {
using namespace xref;
using enum xref::Kind;

std::uint32_t read32(const std::uint8_t *p) {
    std::uint32_t value;
    std::memcpy(&value, p, sizeof(value));
    return value;
}

// Metadata supplies starting addresses, never a caller-to-callee edge.
template<class Seed>
void metadata_roots(const Image &image, Stats &s, Seed seed) {
    auto table = [&](const PeDirectoryInfo &dir) {
        auto data = image.at(dir.rva);
        return data.first(std::min<std::size_t>(dir.size, data.size()));
    };
    auto va_table = [&](const std::uint8_t *p) {
        const auto rva = image.from_va(xref::load_word<std::uint64_t>(p));
        return rva && *rva ? image.at(*rva) : std::span<const std::uint8_t>{};
    };
    const auto &pdata = image.pe.exception;
    const auto rows = image.at(pdata.rva);
    s.table_rows = pdata.size / 12;
    const auto count = std::min(std::size_t(s.table_rows), rows.size() / 12);
    if (pdata.size % 12 || (pdata.rva && !pdata.size)) s.issues |= BadPdata;
    for (; s.rows < count; ++s.rows) {
        const auto *row = rows.data() + 12 * s.rows;
        const auto start = read32(row), end = read32(row + 4);
        if (!start || start >= end || end > image.pe.image_size || !seed(start)) s.issues |= BadPdata;
    }

    const auto &ex = image.xref_dirs.exports;
    if (ex.rva || ex.size) {
        const auto header = table(ex);
        if (header.size() < 40) s.issues |= BadExports;
        else {
            const auto n = read32(header.data() + 20);
            const auto entries = image.at(read32(header.data() + 28));
            const auto bound = std::min(std::size_t(n), entries.size() / 4);
            if (bound < n) s.issues |= BadExports;
            for (std::size_t i = 0; i < bound; ++i) {
                const auto addr = read32(entries.data() + i * 4);
                if (!addr || (addr >= ex.rva && addr - ex.rva < ex.size)) continue;
                if (seed(addr)) ++s.exports; // Data exports are valid too.
                else {
                    const auto &sections = image.pe.sections;
                    const bool data = addr < image.pe.image_size &&
                        std::any_of(sections.begin(), sections.end(), [&](const auto &sec) {
                            const auto size = sec.vsize ? sec.vsize : sec.raw_size;
                            return !(sec.characteristics & 0x20000000u) && addr >= sec.rva && addr - sec.rva < size;
                        });
                    if (!data) s.issues |= BadExports;
                }
            }
        }
    }

    const auto &tls = image.xref_dirs.tls;
    if (tls.rva || tls.size) {
        const auto header = table(tls);
        if (header.size() < 40) s.issues |= BadTls;
        else if (xref::load_word<std::uint64_t>(header.data() + 24)) {
            const auto entries = va_table(header.data() + 24);
            const auto bound = entries.size() / 8;
            std::size_t i = 0;
            for (; i < bound; ++i) {
                const auto va = xref::load_word<std::uint64_t>(entries.data() + i * 8);
                if (!va) break;
                const auto addr = image.from_va(va);
                if (addr && seed(*addr)) ++s.tls;
                else s.issues |= BadTls;
            }
            if (i == bound) s.issues |= BadTls;
        }
    }

    const auto &cfg = image.xref_dirs.load_config;
    if (cfg.rva || cfg.size) {
        const auto header = table(cfg);
        if (header.size() < 4) { s.issues |= BadGuard; return; }
        const auto size = read32(header.data());
        if (size < 4) { s.issues |= BadGuard; return; }
        if (size < 148) return; // Older load configuration has no GuardFlags.
        if (header.size() < 148) { s.issues |= BadGuard; return; }
        const auto flags = read32(header.data() + 144);
        if (!(flags & 0x400)) return;
        const auto stride = 4 + (flags >> 28);
        const auto n = xref::load_word<std::uint64_t>(header.data() + 136);
        const auto entries = va_table(header.data() + 128);
        const auto bound = std::min<std::uint64_t>(n, entries.size() / stride);
        if (bound < n) s.issues |= BadGuard;
        for (std::size_t i = 0; i < bound; ++i) {
            const auto *row = entries.data() + i * stride;
            if (stride > 4 && (row[4] & 3)) continue;
            if (seed(read32(row))) ++s.guard;
            else s.issues |= BadGuard;
        }
    }
}

void compact_pending(std::vector<std::uint32_t> &pending) {
    // Keep the newest occurrence of hot destinations in the original
    // LIFO order. Hash collisions only retain an extra pending visit.
    std::array<std::uint32_t, 4096> latest;
    latest.fill(UINT32_MAX);
    auto write = pending.size();
    for (auto i = pending.size(); i; --i) {
        const auto addr = pending[i - 1];
        auto &last = latest[(addr * UINT32_C(2654435761)) >> 20];
        if (last != addr) {
            last = addr;
            pending[--write] = addr;
        }
    }
    pending.erase(pending.begin(), pending.begin() + write);
}

std::uint64_t trace(const Image &image, EncodedIndex &index, std::vector<Bucket> &buckets) {
    const auto ranges = buckets.size();
    auto &stats = index.stats;
    std::uint64_t next_flush = run_edges;
    ZydisDecoder decoder;
    ZydisDecoderInit(&decoder, ZYDIS_MACHINE_MODE_LONG_64, ZYDIS_STACK_WIDTH_64);
    using Page = xref::InstructionStarts::Page;
    xref::InstructionStarts visited(ranges);
    // A second predecessor may later fall through an already visited register
    // transfer. Only unresolved register sites need one extra bit for this retry.
    std::optional<InstructionStarts> missed;
    Page *missed_page = nullptr;
    std::uint32_t missed_id = UINT32_MAX;
    auto missed_word = [&](std::uint32_t ip) -> std::uint64_t & {
        const auto id = ip >> bucket_shift;
        if (id != missed_id) {
            if (!missed) missed.emplace(ranges, 1024);
            missed_page = &missed->writable(id);
            missed_id = id;
        }
        return (*missed_page)[(ip & bucket_mask) / 64];
    };
    auto retry_near = [&](std::uint32_t ip) {
        if (!missed || !(stats.unresolved_jumps || stats.unresolved_calls)) return false;
        const auto bit = ip % 64;
        constexpr unsigned distance = (xref::register_window - 1) * xref::max_register_step;
        static_assert(distance < 63);
        constexpr auto mask = (UINT64_C(1) << (distance + 1)) - 1;
        if (missed->word(ip) & (mask << bit)) return true;
        const auto next = (std::uint64_t(ip) & ~UINT64_C(63)) + 64;
        return bit + distance >= 64 && next < image.pe.image_size &&
               (missed->word(static_cast<std::uint32_t>(next)) & (mask >> (64 - bit)));
    };
    std::vector<std::uint32_t> pending;
    std::size_t compact_at = 65536;
    Page *page = nullptr;
    std::uint32_t page_id = UINT32_MAX;
    // A branch target or .pdata seed often points to an instruction already
    // reached by fall-through. Avoid translating its RVA a second time.
    auto seen = [&](std::uint32_t ip) {
        return (visited.word(ip) & (UINT64_C(1) << (ip % 64))) != 0;
    };
    // The first executable section has priority even for overlapping sections.
    std::uint32_t text_rva = 0;
    std::span<const std::uint8_t> text;
    for (const auto &section : image.pe.sections) {
        if (section.characteristics & 0x20000000u) {
            text_rva = section.rva;
            if (section.raw_size && section.raw_offset < image.bytes.size())
                text = image.at(text_rva, true);
            break;
        }
    }
    auto add = [&](std::uint32_t target, std::uint32_t ip, xref::Kind kind) {
        if (stats.edges == next_flush) {
            next_flush += run_edges;
            if (!index.flush(buckets, run_edges, false)) throw EdgeStorageError{};
        }
        const auto record = (std::uint64_t(target & bucket_mask) << 35) | (std::uint64_t(ip) << 3) | kind;
        auto &bucket = buckets[target >> bucket_shift];
        // Large target buckets can leave nearly half of every allocation
        // empty under geometric doubling. Keep spare records below ~25%.
        if (bucket.size() == bucket.capacity() && bucket.size() >= 1024 && image.bytes.size() >= (128u<<20))
            bucket.reserve(bucket.size() + bucket.size()/4);
        bucket.push_back(record);
        ++stats.edges;
    };
    xref::FilePointers slots(image);
    auto enqueue = [&](std::uint32_t dest) {
        if (!pending.empty() && pending.back() == dest) return;
        if (pending.size() == compact_at) {
            compact_pending(pending);
            compact_at = pending.size() + std::max<std::size_t>(65536, pending.size());
        }
        pending.push_back(dest);
    };
    auto follow = [&](std::optional<std::uint32_t> dest, std::uint32_t ip, bool call) {
        if (!dest || !*dest) return false;
        if (!(*dest >= text_rva && *dest - text_rva < text.size()) && image.at(*dest, true).empty()) return false;
        add(*dest, ip, call ? IndirectCall : IndirectJump);
        enqueue(*dest);
        return true;
    };
    auto relative = [&](std::uint32_t ip, unsigned length, std::int64_t disp, xref::Kind kind) {
        const auto target = std::int64_t(ip) + length + disp;
        if (target >= 0 && target < image.pe.image_size) {
            const auto dest = static_cast<std::uint32_t>(target);
            add(dest, ip, kind);
            if (kind == Call || kind == Jump || kind == Conditional)
                enqueue(dest);
        } else if (kind == Call || kind == Jump || kind == Conditional) {
            stats.issues |= UnmappedFlow;
        }
    };
    auto walk = [&](std::uint32_t seed) {
        pending.push_back(seed);
        while (!pending.empty()) {
            auto ip = pending.back();
            pending.pop_back();
            if (ip >= image.pe.image_size || seen(ip))
                continue;
            const auto delta = ip - text_rva;
            auto bytes = ip >= text_rva && delta < text.size() ? text.subspan(delta) : image.at(ip, true);
            if (bytes.empty()) {
                stats.issues |= UnmappedFlow;
                continue;
            }
            const auto path_start = ip;
            auto previous = [&](std::uint32_t end) -> unsigned {
                if (end <= path_start) return 0;
                const auto last = end - 1;
                auto word = visited.word(last);
                word &= UINT64_MAX >> (63 - last % 64);
                unsigned distance;
                if (word) {
                    const unsigned bit = 63 - std::countl_zero(word);
                    distance = 1 + last % 64 - bit;
                }
                else {
                    const auto boundary = last & ~std::uint32_t{63};
                    if (boundary <= path_start || end - boundary >= 15) return 0;
                    const auto prior = boundary - 1;
                    word = visited.word(prior);
                    if (!word) return 0;
                    distance = end - boundary + 1 + std::countl_zero(word);
                }
                return distance <= 15 && distance <= end - path_start ? distance : 0;
            };
            while (!bytes.empty()) {
                if (page_id != ip >> bucket_shift) {
                    page_id = ip >> bucket_shift;
                    page = &visited.writable(page_id);
                }
                auto &word = (*page)[(ip & bucket_mask) / 64];
                const auto bit = UINT64_C(1) << (ip % 64);
                if (word & bit) {
                    // Follow recognized register operations from the join, up to the same
                    // seven-instruction window as the backward proof.
                    if (ip != path_start && retry_near(ip)) {
                        for (unsigned n = 0; n < xref::register_window && !bytes.empty() && seen(ip); ++n) {
                            if (const auto tr = xref::near_transfer(bytes); tr.length && tr.reg >= 0) {
                                const auto mask = UINT64_C(1) << (ip % 64);
                                if ((missed->word(ip) & mask) &&
                                    follow(xref::register_target(tr.reg, ip, bytes.data(), image, slots, previous),
                                           ip, tr.call)) {
                                    missed_word(ip) &= ~mask;
                                    --(tr.call ? stats.unresolved_calls : stats.unresolved_jumps);
                                }
                                break;
                            }
                            const auto len = xref::register_step(bytes).length;
                            if (!len) break;
                            ip += len;
                            bytes = bytes.subspan(len);
                        }
                    }
                    break;
                }
                // Every standalone 90 byte is one instruction start. Batch
                // whole untouched bitmap words, stopping before any known join.
                if (!word && ip % 64 == 0 && bytes.size() >= 64 && bytes[0] == 0x90) {
                    static constexpr auto nops = [] {
                        std::array<std::uint8_t, 64> data{};
                        data.fill(0x90);
                        return data;
                    }();
                    const auto word_id = (ip & bucket_mask) / 64;
                    const auto bound = std::min(bytes.size() / 64, page->size() - word_id);
                    std::uint32_t n = 0;
                    while (n < bound && !(*page)[word_id + n] &&
                           !std::memcmp(bytes.data() + 64 * n, nops.data(), 64)) {
                        (*page)[word_id + n++] = UINT64_MAX;
                    }
                    if (n) {
                        const auto length = n * 64;
                        stats.instructions += length;
                        ip += length;
                        bytes = bytes.subspan(length);
                        continue;
                    }
                }
                word |= bit;
                if (bytes.size() >= 15) {
                    const auto step = xref::common_step(bytes.first<15>());
                    if (step.length) {
                        ++stats.instructions;
                        if (step.kind != Linear && step.kind != Return)
                            relative(ip, step.length, step.displacement, step.kind);
                        if (step.kind == Jump || step.kind == Return)
                            break;
                        ip += step.length;
                        bytes = bytes.subspan(step.length);
                        continue;
                    }
                }
                // Canonical near FF /2 and /4 forms are common in import stubs.
                // Prefixed/other addressing forms still go through the full decoder.
                if (const auto tr = xref::near_transfer(bytes); tr.length) {
                    ++stats.instructions;
                    std::optional<std::uint32_t> dest;
                    if (tr.reg < 0) {
                        const auto displacement = xref::detail::signed32(bytes.data() + tr.length - 4);
                        const auto slot = std::int64_t(ip) + tr.length + displacement;
                        if (slot >= 0 && slot < image.pe.image_size) {
                            const auto addr = static_cast<std::uint32_t>(slot);
                            add(addr, ip, Memory);
                            dest = slots.get(addr);
                        }
                    } else {
                        dest = xref::register_target(tr.reg, ip, bytes.data(), image, slots, previous);
                    }
                    if (!follow(dest, ip, tr.call)) {
                        ++(tr.call ? stats.unresolved_calls : stats.unresolved_jumps);
                        if (tr.reg >= 0) missed_word(ip) |= UINT64_C(1) << (ip % 64);
                    }
                    if (!tr.call) break;
                    ip += tr.length;
                    bytes = bytes.subspan(tr.length);
                    continue;
                }
                ZydisDecoderContext context;
                ZydisDecodedInstruction ins;
                if (!ZYAN_SUCCESS(
                        ZydisDecoderDecodeInstruction(&decoder, &context, bytes.data(), bytes.size(), &ins))) {
                    ++stats.stops;
                    break;
                }
                ++stats.instructions;
                const auto category = ins.meta.category;
                const bool call = category == ZYDIS_CATEGORY_CALL;
                const bool jump = category == ZYDIS_CATEGORY_UNCOND_BR;
                const bool cond = category == ZYDIS_CATEGORY_COND_BR;
                if ((call || jump || cond) && ins.raw.imm[0].is_relative) {
                    // In long mode the decoded signed displacement is relative
                    // to the next instruction, with no operand-size truncation.
                    relative(ip, ins.length, ins.raw.imm[0].value.s, call ? Call : jump ? Jump : Conditional);
                } else if ((ins.attributes & ZYDIS_ATTRIB_IS_RELATIVE) && ins.operand_count_visible &&
                           ins.mnemonic != ZYDIS_MNEMONIC_NOP) {
                    ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT];
                    if (ZYAN_SUCCESS(ZydisDecoderDecodeOperands(&decoder, &context, &ins, ops,
                                                                ins.operand_count_visible))) {
                        for (unsigned i = 0; i < ins.operand_count_visible; ++i) {
                            const auto &op = ops[i];
                            if (op.type != ZYDIS_OPERAND_TYPE_MEMORY ||
                                (op.mem.base != ZYDIS_REGISTER_RIP && op.mem.base != ZYDIS_REGISTER_EIP) ||
                                op.mem.segment == ZYDIS_REGISTER_FS || op.mem.segment == ZYDIS_REGISTER_GS)
                                continue;
                            ZyanU64 va;
                            if (!ZYAN_SUCCESS(ZydisCalcAbsoluteAddress(&ins, &op, image.pe.image_base + ip, &va)))
                                continue;
                            if (const auto target = image.from_va(va))
                                add(*target, ip, ins.mnemonic == ZYDIS_MNEMONIC_LEA ? Address : Memory);
                        }
                    }
                }
                if ((call || jump) && !ins.raw.imm[0].is_relative)
                    ++(call ? stats.unresolved_calls : stats.unresolved_jumps);
                if (jump || category == ZYDIS_CATEGORY_RET || category == ZYDIS_CATEGORY_SYSRET ||
                    ins.mnemonic == ZYDIS_MNEMONIC_UD2 || ins.mnemonic == ZYDIS_MNEMONIC_INT3 ||
                    ins.mnemonic == ZYDIS_MNEMONIC_HLT)
                    break;
                if (ins.length > UINT32_MAX - ip)
                    break;
                ip += ins.length;
                bytes = bytes.subspan(ins.length);
            }
            if (bytes.empty()) {
                if (ip < image.pe.image_size && !image.at(ip, true).empty()) enqueue(ip);
                else stats.issues |= UnmappedFlow;
            }
        }
    };
    auto seed = [&](std::uint32_t addr) {
        if (!addr || addr >= image.pe.image_size) return false;
        if (seen(addr)) return true;
        if (!(addr >= text_rva && addr - text_rva < text.size()) && image.at(addr, true).empty()) return false;
        walk(addr);
        return true;
    };
    try {
        if (image.pe.entry_rva && !seed(image.pe.entry_rva)) stats.issues |= BadEntry;
        metadata_roots(image, stats, seed);
    } catch (const xref::BitmapStorageError &) {
        stats.stop = BitmapIO;
    } catch (const EdgeStorageError &) {
        stats.stop = EdgeIO;
    }
    return next_flush - run_edges;
}

void collect(const Image &image, EncodedIndex &index) {
    const auto ranges = (std::uint64_t(image.pe.image_size) + bucket_mask) >> bucket_shift;
    std::vector<Bucket> buckets(ranges);
    // Release visited pages, the worklist and pointer state before allocating
    // the final encoded run. Small inputs only need to encode at this point.
    const auto flushed = trace(image, index, buckets);
    const auto remaining = static_cast<std::uint32_t>(index.stats.edges - flushed);
    if (remaining || !flushed) index.flush(buckets, remaining, true);
}

std::filesystem::path region_path(const std::filesystem::path &file, std::uint32_t region) {
    // The global filename is already an ASCII digest of the input identity
    // and cache version. Region files share its directory and eviction quota.
    const auto key = file.stem().string() + ":xref-region-v1:" + std::to_string(region);
    return file.parent_path() / (sha256_bytes({reinterpret_cast<const std::uint8_t *>(key.data()), key.size()}) + ".qix");
}
} // namespace

NativeAnswer ReferenceIndex::find(const Image &image, const std::filesystem::path &file, std::uint32_t target,
                                  std::uint32_t limit, std::uint32_t skip) {
    const auto id = target >> xref::bucket_shift;
    if (!built_) {
        if (!file.empty()) {
            if (!stored_) stored_.emplace(file);
            if (stored_->valid()) {
                if (auto answer = xref::EncodedIndex::from_disk(stored_->bytes(), target, limit, skip))
                    return std::move(*answer);
            }
            if (mapped_region_ != id) {
                stored_region_.emplace(region_path(file, id));
                mapped_region_ = id;
                region_bytes_ = stored_region_->valid() ? xref::EncodedIndex::checked_region(stored_region_->bytes(), id)
                                                        : std::span<const std::uint8_t>{};
            }
            if (!region_bytes_.empty()) {
                if (auto answer = xref::EncodedIndex::from_disk(region_bytes_, target, limit, skip, true))
                    return std::move(*answer);
            }
            region_bytes_ = {};
            stored_.reset();
            stored_region_.reset();
            mapped_region_ = UINT32_MAX;
        }
        xref::EncodedIndex index;
        collect(image, index);
        if (index.stats.stop != xref::Complete) return index.find(target, limit, skip);
        if (!file.empty()) {
            regional_ = index.exceeds_disk_limit();
            if (!regional_ && index.save(file)) {
                stored_.emplace(file);
                if (stored_->valid()) {
                    if (auto answer = xref::EncodedIndex::from_disk(stored_->bytes(), target, limit, skip))
                        return std::move(*answer);
                }
                stored_.reset();
            }
        }
        built_.emplace(std::move(index));
    }
    if (regional_) {
        if (!directory_saved_) directory_saved_ = built_->save_directory(file);
        if (!published_.contains(id) && built_->cache_region(region_path(file, id), id, file)) published_.insert(id);
    }
    return built_->find(target, limit, skip);
}
} // namespace dfa::native
