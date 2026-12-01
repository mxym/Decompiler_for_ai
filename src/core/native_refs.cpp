#include "native_refs.hpp"
#include "native_exception.hpp"
#include "native_cache.hpp"
#include "native_xref_decode.hpp"
#include "native_xref_step.hpp"
#include "native_xref_replay.hpp"
#include "native_xref_visited.hpp"
#include "native_xref_indirect.hpp"
#include "native_switch.hpp"
#include "native_noreturn.hpp"
#include "dfa/mapped_file.hpp"
#include "dfa/sha256.hpp"
#include <array>
#include <bit>
#include <condition_variable>
#include <cstring>
#include <future>
#include <list>
#include <memory>
#include <mutex>
#include <thread>
#include <unordered_map>
#include <unordered_set>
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
    std::unordered_set<std::uint32_t> gnu_handlers;
    std::vector<Image::RuntimePiece> pending_cleanups;
    if (pdata.size % 12 || (pdata.rva && !pdata.size)) s.issues |= BadPdata;
    for (; s.rows < count; ++s.rows) {
        const auto *row = rows.data() + 12 * s.rows;
        const auto start = read32(row), end = read32(row + 4);
        if (!start || start >= end || end > image.pe.image_size || !seed(start)) {
            s.issues |= BadPdata;
        } else if (auto fn=image.gnu_unwind_record(start,end,read32(row+8))) {
            // GCC can put a landing pad inside its parent .pdata entry. It is
            // a metadata root, never an ordinary call or direct branch edge.
            const bool known=gnu_handlers.contains(fn->handler);
            const auto paths=exception_paths(image,*fn,known);
            if (paths.gnu_roots) {
                gnu_handlers.insert(fn->handler);
                for (const auto &p:paths.paths) seed(p.entry);
            } else if (!known && image.at(fn->handler_data)[1]==0xff) pending_cleanups.push_back(*fn);
        }
    }
    // A static personality can acquire a typed witness later in the table.
    for (const auto &fn:pending_cleanups)
        if (gnu_handlers.contains(fn.handler)) {
            const auto paths=exception_paths(image,fn,true);
            if (paths.gnu_roots) for (const auto &p:paths.paths) seed(p.entry);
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

// At most one complete run is being packed alongside the reachable-code
// walk. On a spill failure its saved counters describe exactly the retained
// references, even if the traversal has already started the following run.
class RunEncoder {
public:
    RunEncoder(EncodedIndex &index, std::uint32_t region) : index_(index), region_(region) {}

    bool submit(std::vector<Bucket> &buckets, std::vector<std::uint8_t> &literal) {
        if (!finish()) return false;
        checkpoint_ = index_.stats;
        if (spare_.empty()) {
            if (std::thread::hardware_concurrency() == 1) parallel_ = false;
            if (parallel_) {
                spare_.resize(buckets.size());
                flags_.resize(literal.size());
            }
        }
        if (!parallel_) {
            failed_ = !index_.flush(buckets, run_edges, false, region_, literal);
            return !failed_;
        }
        spare_.swap(buckets);
        flags_.swap(literal);
        auto encode = [this] { return index_.flush(spare_, run_edges, false, region_, flags_, &checkpoint_); };
        try {
            pending_ = std::async(std::launch::async, encode);
        } catch (const std::system_error &) {
            parallel_ = false;
            failed_ = !encode();
        }
        return !failed_;
    }
    bool finish() {
        if (pending_.valid()) failed_ = !pending_.get();
        if (failed_) {
            index_.stats = checkpoint_;
            index_.stats.stop = EdgeIO;
        }
        return !failed_;
    }
private:
    EncodedIndex &index_;
    std::uint32_t region_;
    bool failed_ = false, parallel_ = true;
    Stats checkpoint_;
    std::vector<Bucket> spare_;
    std::vector<std::uint8_t> flags_;
    std::future<bool> pending_;
};

template<bool one_region>
std::uint32_t trace(const Image &image, EncodedIndex &index, std::vector<Bucket> &buckets,
                    std::vector<std::uint8_t> &literal, std::uint32_t region) {
    const auto ranges = (std::uint64_t(image.pe.image_size) + bucket_mask) >> bucket_shift;
    auto &stats = index.stats;
    std::uint64_t selected = 0;
    auto &recorded = one_region ? selected : stats.edges;
    std::uint64_t next_flush = run_edges;
    RunEncoder encoder(index, region);
    ZydisDecoder decoder;
    ZydisDecoderInit(&decoder, ZYDIS_MACHINE_MODE_LONG_64, ZYDIS_STACK_WIDTH_64);
    using Page = xref::InstructionStarts::Page;
    xref::InstructionStarts visited(ranges);
    xref::InstructionStarts entries(ranges);
    std::vector<std::pair<std::uint32_t,std::uint32_t>> switch_proofs;
    std::vector<std::uint32_t> deferred_switches;
    NoReturnCalls exit_calls(image,true);
    const bool check_exits=!image.nonreturning_imports().empty();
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
    auto add = [&](std::uint32_t target, std::uint32_t ip, xref::Kind kind, bool replayable = false) {
        const auto id = target >> bucket_shift;
        if constexpr (one_region) {
            if (id != region) { ++stats.edges; return; }
        }
        if (recorded == next_flush) {
            next_flush += run_edges;
            if constexpr (one_region) {
                if (!index.flush(buckets, run_edges, false, region, literal)) throw EdgeStorageError{};
            } else if (!encoder.submit(buckets, literal)) throw EdgeStorageError{};
            std::fill(literal.begin(), literal.end(), 0);
        }
        if constexpr (!one_region) {
            if (!replayable) literal[id] = 1;
        }
        const auto record = (std::uint64_t(target & bucket_mask) << 35) | (std::uint64_t(ip) << 3) | kind;
        auto &bucket = buckets[one_region ? 0 : id];
        // Large target buckets can leave nearly half of every allocation
        // empty under geometric doubling. Keep spare records below ~25%.
        if (bucket.size() == bucket.capacity() && bucket.size() >= 1024 && image.bytes.size() >= (128u<<20))
            bucket.reserve(bucket.size() + bucket.size()/4);
        bucket.push_back(record);
        ++recorded;
        if constexpr (one_region) ++stats.edges;
    };
    xref::FilePointers slots(image);
    auto enqueue = [&](std::uint32_t dest) {
        entries.mark(dest);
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
    auto relative = [&](std::uint32_t ip, unsigned length, std::int64_t disp, xref::Kind kind, bool replayable = false) {
        const auto target = std::int64_t(ip) + length + disp;
        if (target >= 0 && target < image.pe.image_size) {
            const auto dest = static_cast<std::uint32_t>(target);
            add(dest, ip, kind, replayable);
            if (kind == Call || kind == Jump || kind == Conditional)
                enqueue(dest);
        } else if (kind == Call || kind == Jump || kind == Conditional) {
            stats.issues |= UnmappedFlow;
        }
    };
    auto previous_start = [&](std::uint32_t end, std::uint32_t path_start) -> unsigned {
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
    auto follow_switch = [&](std::uint32_t jump, std::uint32_t path_start) {
        const auto fn=image.function_range(jump);
        const auto start=fn ? fn->first : 0u;
        const auto end=fn ? fn->second : image.pe.image_size;
        auto table=switch_at(image,jump,start,end,[&](auto ip){return previous_start(ip,path_start);});
        if (!table) return false;
        switch_proofs.emplace_back(table->proof_start,jump);
        auto &targets=table->targets;
        std::sort(targets.begin(),targets.end());
        targets.erase(std::unique(targets.begin(),targets.end()),targets.end());
        for (const auto dest : targets) {
            add(dest,jump,IndirectJump);
            enqueue(dest);
        }
        return true;
    };
    auto walk = [&](std::uint32_t seed) {
        pending.push_back(seed);
        while (!pending.empty()) {
            auto ip = pending.back();
            pending.pop_back();
            if (ip >= image.pe.image_size || seen(ip))
                continue;
            const auto delta = ip - text_rva;
            const bool primary = ip >= text_rva && delta < text.size();
            auto bytes = primary ? text.subspan(delta) : image.at(ip, true);
            if (bytes.empty()) {
                stats.issues |= UnmappedFlow;
                continue;
            }
            const auto path_start = ip;
            auto previous = [&](std::uint32_t end) { return previous_start(end,path_start); };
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
                            relative(ip, step.length, step.displacement, step.kind, primary);
                        if (step.kind == Jump || step.kind == Return)
                            break;
                        if (step.kind==Call && check_exits) {
                            const auto dest=std::int64_t(ip)+step.length+step.displacement;
                            if (dest>=0 && dest<image.pe.image_size && exit_calls.stops(ip,static_cast<std::uint32_t>(dest)))
                                break;
                        }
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
                    if (!follow(dest, ip, tr.call) && (tr.call || tr.reg<0 || !follow_switch(ip,path_start))) {
                        ++(tr.call ? stats.unresolved_calls : stats.unresolved_jumps);
                        if (tr.reg >= 0) {
                            missed_word(ip) |= UINT64_C(1) << (ip % 64);
                            if (!tr.call) deferred_switches.push_back(ip);
                        }
                    }
                    if (!tr.call || (check_exits && exit_calls.stops(ip,dest))) break;
                    ip += tr.length;
                    bytes = bytes.subspan(tr.length);
                    continue;
                }
                ++stats.instructions;
                std::optional<std::uint32_t> callee;
                auto transfer = [&](std::uint32_t source,unsigned length,std::int64_t disp,xref::Kind kind) {
                    relative(source,length,disp,kind);
                    const auto target=std::int64_t(source)+length+disp;
                    if (kind==Call && target>=0 && target<image.pe.image_size) callee=static_cast<std::uint32_t>(target);
                };
                const auto decoded = decode_step(image, decoder, bytes, ip, transfer, add);
                if (!decoded.length) {
                    --stats.instructions;
                    ++stats.stops;
                    break;
                }
                if (decoded.unresolved == IndirectCall) ++stats.unresolved_calls;
                if (decoded.unresolved == IndirectJump && !follow_switch(ip,path_start)) {
                    ++stats.unresolved_jumps;
                    missed_word(ip) |= UINT64_C(1) << (ip%64);
                    deferred_switches.push_back(ip);
                }
                if (decoded.terminal || decoded.length > UINT32_MAX - ip) break;
                if (check_exits && (callee || decoded.unresolved==IndirectCall) && exit_calls.stops(ip,callee)) break;
                ip += decoded.length;
                bytes = bytes.subspan(decoded.length);
            }
            if (bytes.empty()) {
                if (ip < image.pe.image_size && !image.at(ip, true).empty()) enqueue(ip);
                else stats.issues |= UnmappedFlow;
            }
        }
    };
    auto seed = [&](std::uint32_t addr) {
        if (!addr || addr >= image.pe.image_size) return false;
        entries.mark(addr);
        if (seen(addr)) return true;
        if (!(addr >= text_rva && addr - text_rva < text.size()) && image.at(addr, true).empty()) return false;
        walk(addr);
        return true;
    };
    try {
        if (image.pe.entry_rva && !seed(image.pe.entry_rva)) stats.issues |= BadEntry;
        metadata_roots(image, stats, seed);
        // A path may first visit the JMP after its guard, then meet the same
        // decoded suffix from the checked side. Combine only contiguous,
        // re-decoded instructions. New cases can reveal further guarded paths.
        bool progress;
        do {
            progress=false;
            for (std::size_t i=0;i<deferred_switches.size();++i) {
                const auto ip=deferred_switches[i];
                const auto mask=UINT64_C(1)<<(ip%64);
                if (!(missed->word(ip)&mask) || !follow_switch(ip,0)) continue;
                missed_word(ip)&=~mask;
                --stats.unresolved_jumps;
                progress=true;
                if (!pending.empty()) walk(pending.back());
            }
        } while (progress);
        // Entries discovered later can bypass a table's proof. Its guarded
        // edges remain valid possible references, but do not exhaust the jump.
        for (const auto &[first,jump] : switch_proofs) {
            for (std::uint64_t pos=std::uint64_t(first)+1;pos<=jump;) {
                const auto hi=static_cast<unsigned>(std::min<std::uint64_t>(63,jump-(pos&~UINT64_C(63))));
                const auto mask=(UINT64_MAX<<(pos%64)) & (UINT64_MAX>>(63-hi));
                if (entries.word(static_cast<std::uint32_t>(pos)) & mask) { ++stats.unresolved_jumps; break; }
                pos=(pos&~UINT64_C(63))+64;
            }
        }
    } catch (const xref::BitmapStorageError &) {
        stats.stop = BitmapIO;
    } catch (const EdgeStorageError &) {
        stats.stop = EdgeIO;
    }
    if (!encoder.finish()) return 0;
    return static_cast<std::uint32_t>(recorded - (next_flush - run_edges));
}

template<bool one_region = false>
void collect(const Image &image, EncodedIndex &index, std::uint32_t region = 0) {
    const auto ranges = (std::uint64_t(image.pe.image_size) + bucket_mask) >> bucket_shift;
    std::vector<Bucket> buckets(one_region ? 1 : ranges);
    // Only direct records from the shared decoder and the same image mapping
    // may be reconstructed from their instruction bytes on a later lookup.
    std::vector<std::uint8_t> literal(one_region ? 0 : ranges);
    // Release visited pages, the worklist and pointer state before allocating
    // the final encoded run. Small inputs only need to encode at this point.
    const auto remaining = trace<one_region>(image, index, buckets, literal, region);
    if (remaining || !index.stats.edges) index.flush(buckets, remaining, true, region, literal);
}

std::filesystem::path region_path(const std::filesystem::path &file, std::uint32_t region) {
    // The global filename is already an ASCII digest of the input identity
    // and cache version. Region files share its directory and eviction quota.
    const auto key = file.stem().string() + ":xref-region-v1:" + std::to_string(region);
    return file.parent_path() / (sha256_bytes({reinterpret_cast<const std::uint8_t *>(key.data()), key.size()}) + ".qix");
}

bool region_on_disk(const std::filesystem::path &file, std::uint32_t id) {
    std::error_code ec;
    return std::filesystem::is_regular_file(region_path(file, id), ec);
}
} // namespace

// Readers use the verified runs immediately. The writer shares immutable
// runs and bounds the memory it can retain after a query changes region.
class RegionPublisher {
public:
    static constexpr std::size_t memory_limit = 4u << 20;
    explicit RegionPublisher(std::filesystem::path directory)
        : directory_(std::move(directory)), worker_([this] { run(); }) {}
    ~RegionPublisher() {
        {
            std::lock_guard lock(mutex_);
            closing_ = true;
        }
        ready_.notify_one();
        worker_.join();
    }
    void submit(std::uint32_t id, const std::shared_ptr<const xref::EncodedIndex> &index, std::size_t bytes,
                bool revisit) {
        std::unique_lock lock(mutex_);
        const auto known = scheduled_.find(id);
        if (known != scheduled_.end()) {
            if (known->second.queued != queue_.end()) {
                if (revisit) queue_.splice(queue_.end(), queue_, known->second.queued);
                return;
            }
            if (!known->second.saved || !revisit || region_on_disk(directory_, id)) return;
            scheduled_.erase(known);
        }
        space_.wait(lock, [&] { return bytes <= memory_limit - retained_; });
        const auto job = queue_.insert(queue_.end(), {id, index, bytes});
        try {
            scheduled_.emplace(id, Request{job, false});
        } catch (...) {
            queue_.erase(job);
            throw;
        }
        retained_ += bytes;
        // The protected directory occupies one file. Older pending regions
        // would be evicted by this same queue before it could finish writing.
        if (queue_.size() >= xref_cache_file_count) {
            const auto &oldest = queue_.front();
            retained_ -= oldest.bytes;
            scheduled_.erase(oldest.id);
            queue_.pop_front();
        }
        ready_.notify_one();
    }
    void forget_saved(std::uint32_t id) {
        std::lock_guard lock(mutex_);
        const auto it = scheduled_.find(id);
        if (it != scheduled_.end() && it->second.saved) scheduled_.erase(it);
    }
private:
    static constexpr std::size_t batch_size = 64;
    struct Job {
        std::uint32_t id;
        std::shared_ptr<const xref::EncodedIndex> index;
        std::size_t bytes;
        bool saved = false;
    };
    using Jobs = std::list<Job>;
    struct Request {
        Jobs::iterator queued;
        bool saved;
    };
    const std::filesystem::path directory_;
    std::mutex mutex_;
    std::condition_variable ready_, space_;
    Jobs queue_;
    std::unordered_map<std::uint32_t, Request> scheduled_;
    std::size_t retained_ = 0;
    bool closing_ = false;
    std::thread worker_;

    void publish(std::span<Job> jobs) {
        std::array<CacheWrite, batch_size> files;
        for (std::size_t i = 0; i < jobs.size(); ++i) {
            auto &job = jobs[i];
            auto &file = files[i];
            const auto ok = job.index->cache_region(region_path(directory_, job.id), job.id, directory_, &file);
            file.saved = ok && !file.write;
        }
        save_cache_batch(std::span(files).first(jobs.size()), directory_);
        for (std::size_t i = 0; i < jobs.size(); ++i) jobs[i].saved = files[i].saved;
    }
    void run() {
        std::array<Job, batch_size> batch;
        for (;;) {
            std::size_t count;
            {
                std::unique_lock lock(mutex_);
                ready_.wait(lock, [&] { return closing_ || !queue_.empty(); });
                if (queue_.empty()) return;
                count = std::min(batch_size, queue_.size());
                for (std::size_t i = 0; i < count; ++i) {
                    auto &job = queue_.front();
                    scheduled_.at(job.id).queued = queue_.end();
                    batch[i] = std::move(job);
                    queue_.pop_front();
                }
            }
            const auto jobs = std::span(batch).first(count);
            try {
                publish(jobs);
            } catch (const std::exception &) {
                // Unpublished requests can be retried by a later lookup.
            }
            for (auto &job : jobs) job.index.reset();
            std::lock_guard lock(mutex_);
            for (const auto &job : jobs) {
                retained_ -= job.bytes;
                if (job.saved) scheduled_.at(job.id).saved = true;
                else scheduled_.erase(job.id);
            }
            space_.notify_one();
        }
    }
};

ReferenceIndex::ReferenceIndex() = default;
ReferenceIndex::~ReferenceIndex() = default;

void ReferenceIndex::publish(const std::filesystem::path &file, std::uint32_t id,
                             const std::shared_ptr<const xref::EncodedIndex> &index) {
    const bool revisit = std::exchange(last_publish_, id) != id;
    if (published_.contains(id)) {
        if (!revisit || region_on_disk(file, id)) return;
        published_.erase(id);
    }
    const auto bytes = index == built_ ? 0 : index->single_run_capacity();
    if (bytes <= RegionPublisher::memory_limit &&
        (publisher_ || ((directory_saved_ || !directory_.empty()) && published_.size() >= 8))) {
        if (!publisher_) {
            try { publisher_ = std::make_unique<RegionPublisher>(file); }
            catch (const std::system_error &) {} // The calling thread can publish when a worker is unavailable.
        }
        if (publisher_) {
            publisher_->submit(id, index, bytes, revisit);
            return;
        }
    }
    if (index->cache_region(region_path(file, id), id, file)) published_.insert(id);
}

NativeAnswer ReferenceIndex::find(const Image &image, const std::filesystem::path &file, std::uint32_t target,
                                  std::uint32_t limit, std::uint32_t skip) {
    const auto id = target >> xref::bucket_shift;
    if (!built_) {
        if (!file.empty()) {
            if (!stored_) {
                stored_.emplace(file);
                if (stored_->valid()) directory_ = xref::EncodedIndex::checked_directory(stored_->bytes());
            }
            if (!directory_.empty()) {
                if (auto answer = xref::EncodedIndex::empty_region(directory_, id)) return std::move(*answer);
            } else if (stored_->valid()) {
                if (auto answer = xref::EncodedIndex::from_disk(stored_->bytes(), target, limit, skip, false, &image))
                    return std::move(*answer);
            }
            if (mapped_region_ != id) {
                recovered_.reset();
                stored_region_.emplace(region_path(file, id));
                mapped_region_ = id;
                region_bytes_ = stored_region_->valid() ? xref::EncodedIndex::checked_region(stored_region_->bytes(), id)
                                                        : std::span<const std::uint8_t>{};
            }
            if (!region_bytes_.empty()) {
                if (auto answer = xref::EncodedIndex::from_disk(region_bytes_, target, limit, skip, true, &image)) {
                    published_.insert(id);
                    return std::move(*answer);
                }
            }
            if (stored_region_) {
                published_.erase(id);
                if (publisher_) publisher_->forget_saved(id);
                region_bytes_ = {};
                stored_region_.reset();
            }
            const bool no_scratch = replay_ && replay_->storage_limited();
            if (!recovered_ && (no_scratch || xref::EncodedIndex::within_replay_budget(directory_, replay_work_))) {
                if (replay_work_ && !replay_) {
                    replay_ = std::make_unique<xref::SourceReplay>();
                    xref::EncodedIndex::prepare_replay(directory_, *replay_);
                }
                if (auto recovered = xref::EncodedIndex::recover_region(directory_, image, id, replay_work_, replay_.get()))
                    recovered_ = std::make_shared<xref::EncodedIndex>(std::move(*recovered));
                if (!recovered_ && (!walked_region_ || (replay_ && replay_->storage_limited()))) {
                    // An unverified span still needs the normal reachable-code
                    // walk. Store only this region's edges during that walk.
                    // Repeated broad misses in a session share a full index.
                    walked_region_ = true;
                    xref::EncodedIndex exact;
                    collect<true>(image, exact, id);
                    if (exact.stats.stop != xref::Complete) return exact.find(target, limit, skip);
                    recovered_ = std::make_shared<xref::EncodedIndex>(std::move(exact));
                }
            }
            if (recovered_) {
                publish(file, id, recovered_);
                return recovered_->find(target, limit, skip);
            }
            directory_saved_ = !directory_.empty();
            directory_ = {};
            replay_.reset();
            stored_.reset();
            mapped_region_ = UINT32_MAX;
        }
        // A verified quota directory already selected regional persistence.
        // A full fallback in this session can answer and publish from RAM.
        xref::EncodedIndex index{file.empty() || directory_saved_ ? nullptr : &image};
        collect(image, index);
        if (index.stats.stop != xref::Complete) return index.find(target, limit, skip);
        if (!file.empty()) {
            regional_ = index.exceeds_disk_limit();
            if (!regional_) publisher_.reset();
            if (!regional_ && index.save(file)) {
                stored_.emplace(file);
                if (stored_->valid()) {
                    if (auto answer = xref::EncodedIndex::from_disk(stored_->bytes(), target, limit, skip, false, &image))
                        return std::move(*answer);
                }
                stored_.reset();
            }
        }
        built_ = std::make_shared<xref::EncodedIndex>(std::move(index));
    }
    if (regional_) {
        if (!directory_saved_) directory_saved_ = built_->save_directory(file);
        publish(file, id, built_);
    }
    return built_->find(target, limit, skip);
}
} // namespace dfa::native
