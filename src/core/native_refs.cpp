#include "native_refs.hpp"
#include "native_pdata.hpp"
#include "native_decode.hpp"
#include "native_exception.hpp"
#include "native_elf.hpp"
#include "native_cache.hpp"
#include "native_xref_decode.hpp"
#include "native_xref_linear.hpp"
#include "native_xref_step.hpp"
#include "native_xref_replay.hpp"
#include "native_xref_archive.hpp"
#include "native_xref_visited.hpp"
#include "native_xref_indirect.hpp"
#include "native_xref_flow.hpp"
#include "native_xref_probes.hpp"
#include "native_xref_ahead.hpp"
#include "native_switch.hpp"
#include "cfg/settled_dispatch.hpp"
#include "native_noreturn.hpp"
#include "dfa/mapped_file.hpp"
#include "dfa/sha256.hpp"
#include <array>
#include <atomic>
#include <bit>
#include <bitset>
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
    if (image.symbols) {
        s.issues|=SymbolRoots;
        for (const auto rva:image.executable_exports())
            if (seed(rva)) ++s.exports;
        if (image.is_elf()) {
            // Keep the array counter address-based while seeding all
            // independently witnessed loader entries, including resolvers.
            const auto &roots=lifecycle_roots(image);
            std::optional<std::uint32_t> last_counted;
            for (const auto &root:roots.entries) {
                Request::check();
                if (!seed(root.rva)) s.issues|=BadElfLoader;
                else if (root.source!=LifecycleSource::ElfIfunc && root.source!=LifecycleSource::ElfIrelative &&
                         last_counted!=root.rva) {
                    last_counted=root.rva;
                    ++s.tls;
                }
            }
            if (!roots.complete) s.issues|=BadElfLoader;
            Request::check();
            for (const auto rva:elf_landing_roots(image)) {
                if (seed(rva)) ++s.guard;
                else s.issues|=BadElfLandings;
            }
            if (!elf_landings_complete(image)) s.issues|=BadElfLandings;
        }
        return;
    }
    auto table = [&](const PeDirectoryInfo &dir) {
        auto data = image.at(dir.rva);
        return data.first(std::min<std::size_t>(dir.size, data.size()));
    };
    auto va_table = [&](const std::uint8_t *p) {
        const auto rva = image.from_va(xref::load_word<std::uint64_t>(p));
        return rva && *rva ? image.at(*rva) : std::span<const std::uint8_t>{};
    };
    const auto &pdata = image.pe.exception;
    const RuntimeTable rows(image);
    s.table_rows = pdata.size / 12;
    const auto count = std::min(std::size_t(s.table_rows), rows.size() / 12);
    ExceptionRootScan scan{image};
    std::unordered_set<std::uint32_t> gnu_handlers;
    std::vector<Image::RuntimePiece> pending_cleanups;
    if (pdata.size % 12 || (pdata.rva && !pdata.size)) s.issues |= BadPdata;
    std::uint32_t previous_end=0,group_end=0;
    for (; s.rows < count; ++s.rows) {
        if (!(s.rows&255)) Request::check();
        const auto *row = rows.row(s.rows);
        const auto start = read32(row), end = read32(row + 4);
        if (!start || start >= end || end > image.pe.image_size) {
            previous_end=group_end=0;
            s.issues |= BadPdata;
            continue;
        }
        // MSVC may start a chained unwind row on embedded jump-table
        // data. Only the primary is an entry for a verified contiguous
        // group. Real branches, exports and EH roots still seed any
        // interior address. Keep separate cold pieces and broken chains.
        const bool adjacent=start==previous_end;
        previous_end=end;
        if (adjacent && end<=group_end) continue;
        group_end=0;
        const auto meta=rows.metadata(start,end,read32(row+8));
        if (adjacent && meta.chained) {
            const auto group=image.runtime_piece(start);
            if (group && group->win64_unwind && group->begin<start && group->end>=end) {
                group_end=group->end;
                continue;
            }
        }
        if (!seed(start)) {
            previous_end=0;
            s.issues |= BadPdata;
        } else if (const auto &fn=meta.handler) {
            // A handler or continuation can lie inside its owner's .pdata row.
            // Seed it separately without inventing an ordinary control-flow edge.
            const bool known=gnu_handlers.contains(fn->handler);
            const auto paths=scan.get(*fn,known);
            if (paths.gnu_roots || paths.seh_roots || paths.msvc_roots) {
                if (paths.gnu_roots) gnu_handlers.insert(fn->handler);
                for (const auto &p:paths.paths) {
                    seed(p.entry);
                    for (auto target:p.continuations) if (target) seed(target);
                }
            } else if (const auto header=image.at(fn->handler_data);
                       !known && header.size()>=2 && header[0]==0xff && header[1]==0xff)
                pending_cleanups.push_back(*fn);
        }
    }
    // A static personality can acquire a typed witness later in the table.
    for (const auto &fn:pending_cleanups)
        if (gnu_handlers.contains(fn.handler)) {
            const auto paths=scan.get(fn,true);
            if (paths.gnu_roots) for (const auto &p:paths.paths) seed(p.entry);
        }

    if (image.coff && image.coff->has_go_section)
        for (const auto rva:image.coff->load(image).entries()) seed(rva);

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

    const auto &roots=lifecycle_roots(image);
    for (const auto &root:roots.entries) {
        Request::check();
        const bool callback=root.source==LifecycleSource::PeTls;
        if (!seed(root.rva)) s.issues|=callback ? BadTls : BadCrt;
        else if (callback) ++s.tls;
    }
    if (!roots.tls_complete) s.issues|=BadTls;
    if (!roots.crt_complete) s.issues|=BadCrt;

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

// A loader fixup identifies an address literal only when it covers an actual
// immediate field in a reachable instruction. Displacements are handled by
// the ordinary memory decoder, including moffs and absolute SIB operands.
template<class Seen, class Add>
bool relocated_immediates(const Image &image, Seen seen, Add add) {
    const auto dir=image.xref_dirs.relocations;
    if (!dir.present) return true;
    auto data=image.at(dir.rva);
    const bool mapped=data.size()>=dir.size;
    data=data.first(std::min<std::size_t>(data.size(),dir.size));
    const auto &decoder=intel_decoder();
    while (!data.empty()) {
        Request::check();
        if (data.size()<8) return false;
        const auto page=read32(data.data()), length=read32(data.data()+4);
        if ((page&4095) || length<8 || (length&3) || length>data.size()) return false;
        const auto rows=data.first(length);
        data=data.subspan(length);
        const bool executable=std::any_of(image.pe.sections.begin(),image.pe.sections.end(),[&](const auto &s) {
            return (s.characteristics&0x20000000u) && std::uint64_t(page)+4096>s.rva &&
                   std::uint64_t(s.rva)+s.raw_size>page;
        });
        if (!executable) continue;
        std::bitset<4096> used;
        for (std::size_t i=8;i<rows.size();i+=2) {
            const auto fixup=load_word<std::uint16_t>(rows.data()+i);
            const auto type=fixup>>12, off=fixup&4095;
            if ((type!=10 && type!=3) || used[off]) continue;
            const unsigned width=type==10 ? 8u : 4u;
            const auto field=page+off;
            if (std::uint64_t(field)+width>image.pe.image_size) continue;
            used.set(off);
            for (unsigned back=1;back<=15-width && back<=field;++back) {
                const auto ip=field-back;
                if (!seen(ip)) continue;
                ZydisDecodedInstruction ins;
                ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
                if (!decoder.read(image.at(ip,true),ins,ops) || ins.length<back+width) continue;
                for (const auto &imm:ins.raw.imm) {
                    if (imm.is_relative || imm.offset!=back || imm.size!=width*8) continue;
                    if (auto target=image.from_va(imm.value.u)) add(*target,ip,Address);
                    else if (width==4 && !imm.is_signed) {
                        if (auto target=image.from_va(static_cast<std::uint32_t>(imm.value.u))) add(*target,ip,Address);
                    }
                }
            }
        }
    }
    return mapped;
}

void compact_pending(std::vector<std::uint32_t> &pending,const xref::InstructionStarts &visited) {
    // Keep the newest occurrence of hot destinations in the original
    // LIFO order. Hash collisions only retain an extra pending visit.
    std::array<std::uint32_t, 4096> latest;
    latest.fill(UINT32_MAX);
    auto write = pending.size();
    for (auto i = pending.size(); i; --i) {
        const auto addr = pending[i - 1];
        // A forward branch often rejoins the same long fall-through path
        // before its queued visit. Discard only confirmed starts in memory.
        // An evicted bitmap is checked normally when the visit is popped.
        if (visited.resident_word(addr).value_or(0) & (UINT64_C(1) << (addr % 64))) continue;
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
        auto encode = [this,stop=Request::token()] {
            Request context(stop);
            Request::check();
            return index_.flush(spare_, run_edges, false, region_, flags_, &checkpoint_);
        };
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

struct TransferSite {
    std::uint32_t ip,primary,producer;
    xref::PointerSource source;
    bool call, unresolved;
    std::uint32_t first_page=0,last_page=0,version=0;
};

// Every worker reads the same frozen graph. The one-entry pointer cache
// belongs to its worker. Results stay in discovery order for the publisher.
void resolve_batch(const Image &image,TransferFlow &flow,const TransferPaths::Previous &previous,
                   std::span<TransferSite *const> jobs,std::span<TransferTargets> results,unsigned workers) {
    std::atomic_size_t cursor{};
    const auto stop=Request::token();
    auto work=[&] {
        DecoderScope decode;
        Request context(stop);
        FilePointers local(image);
        for (;;) {
            const auto first=cursor.fetch_add(16,std::memory_order_relaxed);
            if (first>=jobs.size() || stop.stop_requested()) break;
            const auto end=std::min(first+16,jobs.size());
            for (auto i=first;i<end;++i) {
                const auto &s=*jobs[i];
                results[i]=flow.resolve(image,local,s.ip,s.source,previous);
            }
        }
    };
    std::vector<std::future<void>> running;
    running.reserve(workers-1);
    for (unsigned i=1;i<workers;++i) {
        try { running.push_back(std::async(std::launch::async,work)); }
        catch (const std::system_error &) { break; }
    }
    work();
    for (auto &job:running) job.get();
    Request::check();
}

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
    xref::TransferFlow flow(ranges,entries);
    std::vector<TransferSite> sites;
    struct ApxSite { std::uint32_t producer,ip; bool call; };
    std::vector<ApxSite> apx_sites;
    std::unordered_set<std::uint64_t> extra_edges;
    std::unordered_set<std::uint32_t> table_sites;
    SettledDispatch switches;
    struct DeferredSwitch { std::uint32_t ip; std::size_t site; std::uint32_t version=0; };
    std::vector<DeferredSwitch> deferred_switches;
    // A page update schedules all jumps on that page, even if the new
    // instruction is in a different function. Reuse a failed table probe
    // only when its exact predecessor sequence and table graph agree.
    // The last address plus successive instruction lengths is lossless.
    std::vector<SwitchPath> failures;
    NoReturnCalls exit_calls(image,true);
    const bool check_exits=image.is_elf() || windows_user_subsystem(image.pe.subsystem) || !image.nonreturning_imports().empty();
    std::vector<std::uint32_t> pending;
    std::size_t compact_at = 65536;
    Page *page = nullptr;
    std::uint32_t page_id = UINT32_MAX;
    // A branch target or .pdata seed often points to an instruction already
    // reached by fall-through. Avoid translating its RVA a second time.
    auto seen = [&](std::uint32_t ip) {
        const auto word = (ip >> bucket_shift) == page_id ? (*page)[(ip & bucket_mask) / 64] : visited.word(ip);
        return (word & (UINT64_C(1) << (ip % 64))) != 0;
    };
    // The first executable section has priority even for overlapping sections.
    std::uint32_t text_rva = 0;
    std::span<const std::uint8_t> text;
    for (const auto &section : image.pe.sections) {
        if (section.characteristics & 0x20000000u) {
            text_rva = section.rva;
            if (section.raw_size && section.raw_offset < image.bytes.size())
                text = image.physical_at(text_rva, true);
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
        const auto word = (dest >> bucket_shift) == page_id ? (*page)[(dest & bucket_mask) / 64]
                                                            : visited.resident_word(dest).value_or(0);
        if (word & (UINT64_C(1) << (dest % 64))) return;
        if (pending.size() == compact_at) {
            compact_pending(pending,visited);
            compact_at = pending.size() + std::max<std::size_t>(65536, pending.size());
        }
        pending.push_back(dest);
    };
    auto follow = [&](std::optional<std::uint32_t> dest, std::uint32_t ip, bool call) {
        if (!dest || !*dest) return false;
        if (!(*dest >= text_rva && *dest - text_rva < text.size()) && image.physical_at(*dest, true).empty()) return false;
        add(*dest, ip, call ? IndirectCall : IndirectJump);
        if (call) flow.root(*dest); else flow.branch(ip,*dest);
        enqueue(*dest);
        return true;
    };
    auto relative = [&](std::uint32_t ip, unsigned length, std::int64_t disp, xref::Kind kind, bool replayable = false) {
        const auto target = std::int64_t(ip) + length + disp;
        if (target >= 0 && target < image.pe.image_size) {
            const auto dest = static_cast<std::uint32_t>(target);
            add(dest, ip, kind, replayable);
            if (kind==Call || kind==Jump || kind==Conditional) {
                if (kind==Call) flow.root(dest); else flow.branch(ip,dest);
                enqueue(dest);
            }
            return dest;
        } else if (kind == Call || kind == Jump || kind == Conditional) {
            stats.issues |= UnmappedFlow;
        }
        return UINT32_MAX;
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
    // A second dispatch may be reachable only via a case of the first.
    // Visits to other functions can interleave two switches in this
    // one, including between the first traversal and a retry. Key by
    // owner, not by a single hash slot. Charge the combined storage of
    // the former 64 slots only as functions actually acquire tables.
    struct LocalTables {
        std::uint64_t owner=0;
        std::map<std::uint32_t,SwitchTable> tables;
        std::uint32_t bytes=0,version=0;
        std::uint64_t trail=0;
    };
    constexpr std::size_t table_budget=4u<<20;
    std::list<LocalTables> recent_tables;
    std::unordered_map<std::uint64_t,typename decltype(recent_tables)::iterator> owners;
    std::size_t table_bytes=0;
    SwitchFacts facts;
    SwitchAhead ahead;
    std::uint64_t fact_owner=0;
    std::uint32_t table_version=0;
    auto follow_switch = [&](std::uint32_t jump,std::uint32_t path_start,bool retry=false,
                             SwitchBatch::Probe *probe=nullptr) {
        auto fn=image.function_range(jump);
        if (!fn) fn=image.export_window(jump);
        const auto start=fn ? fn->first : 0u;
        const auto end=fn ? fn->second : image.pe.image_size;
        const auto owner=(std::uint64_t(start)<<32)|end;
        const auto cached=fn ? owners.find(owner) : owners.end();
        const auto *known=cached==owners.end() ? nullptr : &cached->second->tables;
        if (retry && known && known->contains(jump)) return false;
        if (owner!=fact_owner || !known) {
            facts.clear_walk();
            fact_owner=owner;
        }
        facts.version=known ? cached->second->version : 0;
        SwitchSequence sequence;
        const auto ips=switch_window(sequence,jump,start,[&](auto ip){return previous_start(ip,path_start);});
        // Collisions only evict. A provisional table rejected by the
        // visited-boundary checks below depends on more than this window.
        const auto key=(jump*0x9e3779b9u)>>(32-14);
        if (retry && (!known || facts.version) && !failures.empty() && failures[key].matches(ips,facts.version))
            return false;
        std::uint64_t ticket=0;
        std::optional<SwitchTable> table;
        if (!retry && (!known || !known->empty()) &&
            ahead.take(owner,known ? cached->second->trail : 0,known ? known->size() : 0,ips,table,ticket))
            facts.clear_walk();
        else if (probe && probe->matches(start,end,facts.version,known,ips))
            table=std::move(probe->table);
        else table=read_switch(image,ips,start,end,SwitchView::Destinations,known,&facts);
        if (!table) {
            if (ips.size()>=3 && (!known || facts.version)) {
                if (failures.empty()) failures.resize(1u<<14);
                failures[key].record(ips,facts.version);
            }
            return false;
        }
        // A local label needs to agree with the instructions already
        // reached, even when the bytes at the label decode on their own.
        if (table->roots_only) for (auto dest:table->targets) {
            ZydisDecodedInstruction ins;
            if (const auto n=previous_start(dest,start);n &&
                (!intel_decoder().read(image.at(dest-n,true),ins,nullptr) || ins.length>n)) return false;
            if (!intel_decoder().read(image.at(dest,true),ins,nullptr) || ins.length>end-dest) return false;
            const auto n=previous_start(dest+ins.length,dest);
            if (n && n<ins.length) return false;
        }
        facts.adding(*table);
        // Keep provisional tables in the bounded owner graph for sibling
        // proofs. Their labels have no unconditional jump in the index.
        // Leave this site eligible for independent register resolution.
        const bool publish=!table->roots_only;
        if (publish) {
            switches.remember(jump,*table);
            if constexpr (!one_region) {
                if (!retry && switches.sites.size()==1) ahead.start(image,facts);
            }
            table_sites.insert(jump);
        }
        for (const auto dest : table->targets) {
            if (retry && extra_edges.contains((std::uint64_t(jump)<<32)|dest)) continue;
            if (publish) {
                add(dest,jump,IndirectJump);
                flow.branch(jump,dest);
            } else flow.root(dest);
            enqueue(dest);
        }
        if (fn) {
            if (!known) {
                auto &item=recent_tables.emplace_front();
                item.owner=owner;
                item.bytes=sizeof(LocalTables)+8*sizeof(void *);
                table_bytes+=item.bytes;
                owners.emplace(owner,recent_tables.begin());
            } else recent_tables.splice(recent_tables.begin(),recent_tables,cached->second);
            auto &item=recent_tables.front();
            const auto cost=xref::table_cost(*table);
            if (item.bytes+cost<=table_budget && item.tables.emplace(jump,std::move(*table)).second) {
                // Eviction and later re-creation must never reuse a prior
                // generation, even for the same owner and table count.
                item.version=++table_version;
                // A serial or unrelated insertion breaks the predicted
                // prefix, even if the number of tables still agrees.
                item.trail=ticket;
                item.bytes+=static_cast<std::uint32_t>(cost);
                table_bytes+=cost;
            }
            while (table_bytes>table_budget) {
                const auto &old=recent_tables.back();
                owners.erase(old.owner);
                table_bytes-=old.bytes;
                recent_tables.pop_back();
            }
        }
        return publish;
    };
    std::array<std::uint8_t,256> scratch;
    unsigned poll=0;
    auto walk = [&](std::uint32_t seed) {
        pending.push_back(seed);
        while (!pending.empty()) {
            if (!(++poll&1023)) Request::check();
            auto ip = pending.back();
            pending.pop_back();
            if (ip >= image.pe.image_size || seen(ip))
                continue;
            const auto delta = ip - text_rva;
            bool primary = ip >= text_rva && delta < text.size();
            auto bytes = primary ? text.subspan(delta) : image.physical_at(ip, true);
            const auto joined_end=image.windows ? image.available_end(ip,bytes.size()) : 0u;
            if (bytes.empty()) {
                stats.issues |= UnmappedFlow;
                continue;
            }
            const auto path_start = ip;
            flow.touch(ip);
            auto previous = [&](std::uint32_t end) { return previous_start(end,path_start); };
            while (!bytes.empty() || ip<joined_end) {
                if (!(++poll&1023)) Request::check();
                if (bytes.size()<15 && ip<joined_end && bytes.size()<joined_end-ip) {
                    // A long straight-line walk may exhaust the initial
                    // window in the middle of an instruction. Keep the
                    // visited and predecessor state across that seam.
                    bytes=image.stream_at(ip,joined_end,scratch);
                    primary=false;
                    if (bytes.empty()) break;
                }
                if (page_id != ip >> bucket_shift) {
                    page_id = ip >> bucket_shift;
                    page = &visited.writable(page_id);
                    flow.touch(ip);
                }
                auto &word = (*page)[(ip & bucket_mask) / 64];
                const auto bit = UINT64_C(1) << (ip % 64);
                if (word & bit) break;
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
                    const xref::TraceOpcode opcode(bytes.data());
                    // A run of ordinary instructions has no edges or transfer
                    // state to publish. Mark its individual starts together,
                    // stopping at the first known join or bitmap word boundary.
                    if (const auto first = opcode.linear_length()) {
                        const auto within = ip % 64;
                        const auto limit = std::min<std::size_t>(64 - within, bytes.size() - 14);
                        auto marks = bit;
                        unsigned length = first, instructions = 1;
                        while (length < limit) {
                            const auto next_bit = UINT64_C(1) << (within + length);
                            if (word & next_bit) break;
                            const auto next = xref::TraceOpcode(bytes.data() + length).linear_length();
                            if (!next) break;
                            marks |= next_bit;
                            length += next;
                            ++instructions;
                        }
                        word |= marks;
                        stats.instructions += instructions;
                        ip += length;
                        bytes = bytes.subspan(length);
                        continue;
                    }
                    const auto window = bytes.first<15>();
                    auto step = opcode.transfer();
                    if (!step.length) step = xref::common_step(window);
                    const bool replayable = step.length != 0;
                    if (!replayable) step = xref::extra_step(window);
                    if (step.length) {
                        ++stats.instructions;
                        if (step.kind == Return || step.kind == Trap)
                            break;
                        if (step.kind != Linear) {
                            const auto dest = relative(ip, step.length, step.displacement, step.kind, primary && replayable);
                            if (step.kind == Jump || (step.kind == Call && check_exits && dest != UINT32_MAX &&
                                                      exit_calls.stops(ip, dest))) break;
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
                    std::uint32_t producer=ip;
                    bool imported=false;
                    if (tr.reg < 0) {
                        const auto displacement = xref::detail::signed32(bytes.data() + tr.length - 4);
                        const auto slot = std::int64_t(ip) + tr.length + displacement;
                        if (slot >= 0 && slot < image.pe.image_size) {
                            const auto addr = static_cast<std::uint32_t>(slot);
                            add(addr, ip, Memory);
                            dest = slots.get(addr);
                            imported=!dest && ordinary_import_slot(image,addr);
                            if (!dest && !imported && slots.writable(addr))
                                sites.push_back({ip,UINT32_MAX,ip,xref::PointerSource::global(addr),tr.call,true});
                        }
                    } else {
                        dest=xref::register_target(tr.reg,ip,image.windows ? nullptr : bytes.data(),
                                                   image,slots,previous,producer);
                    }
                    const bool followed=imported || follow(dest,ip,tr.call);
                    if (!followed && (tr.call || tr.reg<0 || !follow_switch(ip,path_start))) {
                        ++(tr.call ? stats.unresolved_calls : stats.unresolved_jumps);
                        if (tr.reg>=0 && !tr.call) deferred_switches.push_back({ip,sites.size()});
                    }
                    if (tr.reg>=0 && !table_sites.contains(ip))
                        sites.push_back({ip,followed ? *dest : UINT32_MAX,producer,{tr.reg},tr.call,!followed});
                    if (!tr.call || (check_exits && tr.reg<0 && exit_calls.stops(ip,dest))) break;
                    ip += tr.length;
                    bytes = bytes.subspan(tr.length);
                    continue;
                }
                ++stats.instructions;
                std::optional<std::uint32_t> callee;
                auto transfer = [&](std::uint32_t source,unsigned length,std::int64_t disp,xref::Kind kind) {
                    const auto target = relative(source, length, disp, kind);
                    if (kind == Call && target != UINT32_MAX) callee = target;
                };
                const auto decoded = decode_step(image, decoder, bytes, ip, transfer, add);
                if (!decoded.length) {
                    --stats.instructions;
                    ++stats.stops;
                    break;
                }
                if (decoded.unresolved==IndirectCall || decoded.unresolved==IndirectJump) {
                    const bool call=decoded.unresolved==IndirectCall;
                    auto producer=ip;
                    if (decoded.slot) callee=slots.get(*decoded.slot);
                    else if (decoded.apx_register<32)
                        callee=xref::apx_register_target(decoded.apx_register,ip,image,slots,previous,producer);
                    const bool imported=decoded.slot && !callee && ordinary_import_slot(image,*decoded.slot);
                    const bool followed=imported || follow(callee,ip,call);
                    if (followed && decoded.apx_register<32) apx_sites.push_back({producer,ip,call});
                    if (!followed && (call || !follow_switch(ip,path_start))) {
                        ++(call ? stats.unresolved_calls : stats.unresolved_jumps);
                        const bool global=decoded.slot && slots.writable(*decoded.slot);
                        const bool track=decoded.reg>=0 || decoded.frame>=0 || decoded.indexed || global;
                        if (!call) deferred_switches.push_back({ip,track ? sites.size() : SIZE_MAX});
                        if (track)
                            sites.push_back({ip,UINT32_MAX,ip,
                                global ? xref::PointerSource::global(*decoded.slot) : xref::PointerSource{
                                    decoded.frame>=0 ? decoded.frame : decoded.reg,decoded.frame>=0,false,decoded.displacement,decoded.indexed},call,true});
                    }
                }
                if (decoded.terminal || decoded.length > UINT32_MAX - ip) break;
                if (check_exits && (callee || decoded.unresolved==IndirectCall) && exit_calls.stops(ip,callee)) break;
                ip += decoded.length;
                bytes = bytes.subspan(decoded.length);
            }
            if (bytes.empty()) {
                if (ip < image.pe.image_size && !image.physical_at(ip, true).empty()) enqueue(ip);
                else stats.issues |= UnmappedFlow;
            }
        }
    };
    auto seed = [&](std::uint32_t addr) {
        if (!(++poll&1023)) Request::check();
        if ((!addr && !image.symbols) || addr >= image.pe.image_size) return false;
        entries.mark(addr);
        flow.root(addr);
        if (seen(addr)) return true;
        if (!(addr >= text_rva && addr - text_rva < text.size()) && image.physical_at(addr, true).empty()) return false;
        walk(addr);
        return true;
    };
    try {
        if (image.has_entry() && !seed(image.pe.entry_rva)) stats.issues |= BadEntry;
        metadata_roots(image, stats, seed);
        ahead.finish();
        // Of all labels in (first,last], the highest determines whether
        // any explicit edge skips the guard. Zero means no such label.
        auto last_entry=[&](std::uint32_t first,std::uint32_t last) -> std::uint32_t {
            while (last>first) {
                const auto base=last&~63u;
                const auto word=entries.word(last)&(UINT64_MAX>>(63-last%64));
                if (word) {
                    const auto ip=base+63-std::countl_zero(word);
                    return ip>first ? ip : 0;
                }
                if (base<=first) break;
                last=base-1;
            }
            return 0;
        };
        struct NewEdge { std::uint32_t source,target; bool call; };
        std::vector<NewEdge> found;
        constexpr std::size_t batch_size=8192;
        std::vector<TransferSite *> jobs;
        std::vector<TransferTargets> results;
        const TransferPaths::Previous previous=[&](auto at){return previous_start(at,0);};
        SwitchBatch batch;
        const auto switch_workers=image.symbols || image.dump ? 1u :
            std::clamp(std::thread::hardware_concurrency(),1u,4u);
        auto candidate=[&](const DeferredSwitch &d) {
            return !table_sites.contains(d.ip) && flow.changed((d.ip>480 ? d.ip-480 : 0)>>16,d.ip>>16,d.version);
        };
        auto prepare=[&](std::span<const DeferredSwitch> group) {
            if (switch_workers<2 || group.size()<256) return false;
            batch.reset(group.size());
            for (std::size_t i=0;i<group.size();++i) {
                if (!(i&127)) Request::check();
                if (!candidate(group[i])) continue;
                const auto ip=group[i].ip;
                const auto fn=image.function_range(ip);
                if (!fn || fn->second-fn->first>(256u<<10)) continue;
                const auto [start,end]=*fn;
                const auto owner=owners.find((std::uint64_t(start)<<32)|end);
                const auto *known=owner==owners.end() ? nullptr : &owner->second->tables;
                if (known && (known->contains(ip) || !owner->second->version)) continue;
                const auto version=known ? owner->second->version : 0;
                SwitchSequence sequence;
                const auto ips=switch_window(sequence,ip,start,previous);
                const auto key=(ip*0x9e3779b9u)>>(32-14);
                if (ips.size()<3 || (!failures.empty() && failures[key].matches(ips,version))) continue;
                batch.add(i,start,end,version,known,ips);
            }
            if (!batch.evaluate(image,facts,switch_workers)) return false;
            fact_owner=0;
            return true;
        };
        for (;;) {
            // Each proof reads a fixed graph. Apply all discoveries together
            // to avoid re-sorting a predecessor page per recovered jump.
            found.clear();
            bool switched=false;
            for (std::size_t first=0;first<deferred_switches.size();first+=SwitchBatch::width) {
                const auto count=std::min(SwitchBatch::width,deferred_switches.size()-first);
                auto group=std::span(deferred_switches).subspan(first,count);
                bool prepared=false;
                try {
                    prepared=prepare(group);
                } catch (const std::bad_alloc &) {
                    // The optional probes must not turn a serially feasible
                    // image into a failure. All workers have joined here.
                    batch.release();
                    facts.clear_walk();
                    fact_owner=0;
                }
                for (std::size_t i=0;i<group.size();++i) {
                    if (!(i&127)) Request::check();
                    // An earlier success can change eligibility or replace
                    // this owner's tables. Re-check both in discovery order.
                    auto &d=group[i];
                    if (!candidate(d)) continue;
                    d.version=flow.version;
                    if (!follow_switch(d.ip,0,true,prepared ? batch.get(i) : nullptr)) continue;
                    if (d.site==SIZE_MAX || sites[d.site].unresolved) --stats.unresolved_jumps;
                    switched=true;
                }
                batch.release();
            }
            auto apply=[&](TransferSite &s,const TransferTargets &proof) {
                s.first_page=proof.first_page; s.last_page=proof.last_page;
                for (auto dest:proof.values) {
                    const auto key=(std::uint64_t(s.ip)<<32)|dest;
                    if (dest!=s.primary && extra_edges.insert(key).second) found.push_back({s.ip,dest,s.call});
                }
                for (auto slot:proof.imports) {
                    const auto key=(std::uint64_t(s.ip)<<32)|slot;
                    if (extra_edges.insert(key).second) add(slot,s.ip,ImportUse);
                }
                auto &unresolved=s.call ? stats.unresolved_calls : stats.unresolved_jumps;
                if (s.unresolved && proof.complete) --unresolved;
                if (!s.unresolved && !proof.complete) ++unresolved;
                s.unresolved=!proof.complete;
            };
            // Resolve against a fixed predecessor graph. Commit in discovery
            // order so thread scheduling cannot change the next worklist,
            // run boundaries, or the order of records on disk.
            bool prepared=false;
            auto resolve=[&] {
                if (jobs.empty()) return;
                const auto threads=std::thread::hardware_concurrency();
                const auto workers=std::min({8u,threads>1 ? threads-1 : 1u,
                    static_cast<unsigned>((jobs.size()+127)/128)});
                if (workers>1 && !prepared) prepared=flow.prepare_readers();
                if (workers==1 || !prepared) {
                    for (auto *s:jobs) {
                        if (!(++poll&15)) Request::check();
                        apply(*s,flow.resolve(image,slots,s->ip,s->source,previous));
                    }
                } else {
                    results.resize(jobs.size());
                    resolve_batch(image,flow,previous,jobs,results,workers);
                    for (std::size_t i=0;i<jobs.size();++i) apply(*jobs[i],results[i]);
                    results.clear();
                }
                jobs.clear();
            };
            for (auto &s:sites) {
                if (!(++poll&1023)) Request::check();
                if (table_sites.contains(s.ip) || !flow.changed(s.first_page,s.last_page,s.version)) continue;
                s.version=flow.version;
                if (s.primary!=UINT32_MAX && !last_entry(s.producer,s.ip)) {
                    s.first_page=s.producer>>16; s.last_page=s.ip>>16;
                    continue;
                }
                jobs.push_back(&s);
                if (jobs.size()==batch_size) resolve();
            }
            resolve();
            if (!switched && found.empty() && pending.empty()) break;
            ++flow.version;
            for (auto e:found) follow(e.target,e.source,e.call);
            if (!pending.empty()) walk(pending.back());
        }
        // A later edge may bypass the verified producer. Its target is
        // still real on the original path, but other paths remain open.
        for (const auto &s:apx_sites)
            if (last_entry(s.producer,s.ip)) ++(s.call ? stats.unresolved_calls : stats.unresolved_jumps);
        if (!relocated_immediates(image,seen,add)) stats.issues |= BadRelocations;
        if (!flow.available()) stats.stop=PredecessorIO;
        auto recheck_switch=[&](std::uint32_t first,std::uint32_t jump,std::uint32_t alternate) {
            if (image.symbols) return false;
            // An alternate edge may target the comparison, bypassing
            // the local dword update. Recheck just those entries after
            // the index has finished tracing predecessors.
            const bool bypass=alternate>first && [&] {
                ZydisDecodedInstruction ins;
                ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
                return intel_decoder().read(image.at(first,true),ins,ops) && ins.length==alternate-first &&
                    (ins.mnemonic==ZYDIS_MNEMONIC_INC || ins.mnemonic==ZYDIS_MNEMONIC_DEC) &&
                    ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[0].size==32;
            }();
            if (!bypass && !image.xref_dirs.exports.present) return false;
            auto fn=image.function_range(jump);
            if (!fn) fn=image.export_window(jump);
            if (!fn) return false;
            const auto [start,end]=*fn;
            const auto &exports=image.executable_exports();
            const bool exported=std::binary_search(exports.begin(),exports.end(),start);
            if (end<=start || end-start>65536 || (!exported && !bypass) || image.go_code(start) ||
                !image.readonly_section(start,end-start,true) || !image.contiguous_code(start,end-start)) return false;
            // Keep the existing table budget. Without the original destinations
            // there is no basis for comparing a second, ordered interpretation.
            const auto owner=owners.find((std::uint64_t(start)<<32)|end);
            if (owner==owners.end() || owner->second->tables.size()!=1) return false;
            const auto &[site,indexed]=*owner->second->tables.begin();
            if (site!=jump || indexed.prefix || indexed.targets.empty() ||
                indexed.targets.front()<start || indexed.targets.back()>=end ||
                !flow.single_entry_switch(image,visited,start,end,jump)) return false;
            if (bypass && alternate==indexed.compare && !indexed.partial_paths) {
                auto from_guard=switch_at(image,jump,start,end,[&](auto ip){return previous_start(ip,alternate);},
                                          SwitchView::Destinations);
                if (from_guard && from_guard->proof_start==alternate && !from_guard->possible() &&
                    !from_guard->roots_only && from_guard->targets==indexed.targets) return true;
            }
            if (!exported) return false;
            auto ordered=switch_at(image,jump,start,end,[&](auto ip){return previous_start(ip,0);});
            if (!ordered || !ordered->loop || ordered->prefix || ordered->proof_start!=indexed.proof_start ||
                ordered->partial_paths!=indexed.partial_paths) return false;
            // Back edges before the selector can preserve a hoisted base.
            // Check every physical case before reducing them to xref targets.
            std::map<std::uint32_t,SwitchTable> tables;
            auto &table=tables.emplace(jump,std::move(*ordered)).first->second;
            if (alternate) note_switch_entry(tables,alternate);
            std::string partial;
            switch_coverage(image,tables,partial,start,jump);
            if (!partial.empty() || table.possible()) return false;
            auto &targets=table.targets;
            std::sort(targets.begin(),targets.end());
            targets.erase(std::unique(targets.begin(),targets.end()),targets.end());
            return targets==indexed.targets;
        };
        for (auto &proof:switches.sites) proof.alternate=last_entry(proof.begin,proof.jump);
        if (flow.available()) switches.review(image,flow,visited,slots,previous);
        for (const auto &proof:switches.sites) {
            if (!(++poll&255)) Request::check();
            const auto first=proof.begin,jump=proof.jump;
            const auto partial=proof.partial;
            const auto alternate=proof.alternate;
            if (proof.closed) continue;
            if ((partial || alternate) && !recheck_switch(first,jump,alternate)) ++stats.unresolved_jumps;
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
    Request::check();
    if (remaining || !index.stats.edges) index.flush(buckets, remaining, true, region, literal);
    Request::check();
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
    static constexpr std::size_t queue_limit = 32u << 20;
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
            if (!known->second.saved || !revisit || region_on_disk(directory_, id) ||
                (bytes && xref::RegionArchives::contains(directory_,id))) return;
            scheduled_.erase(known);
        }
        while (bytes>queue_limit-retained_) {
            xref::Request::check();
            space_.wait_for(lock,std::chrono::milliseconds(8));
        }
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
    static constexpr std::size_t batch_size = 64, recovery_batch = 512;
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
        std::vector<CacheWrite> files(jobs.size());
        std::vector<xref::RegionArchives::Member> members;
        for (std::size_t i = 0; i < jobs.size(); ++i) {
            auto &job = jobs[i];
            auto &file = files[i];
            const auto ok = job.index->cache_region(region_path(directory_, job.id), job.id, directory_, &file);
            file.saved = ok && !file.write;
            if (job.bytes && file.write) members.push_back({job.id,&file});
        }
        // A global resident index shares one allocation across its
        // writes. Recovered runs instead own separate buffers and would
        // block the reader behind thousands of tiny file creations.
        if (members.size()>=batch_size/4) {
            xref::RegionArchives::save(directory_,members);
            for (auto &file:files) if (file.saved) file.write={};
        }
        if (std::any_of(files.begin(),files.end(),[](const auto &f){return bool(f.write);}))
            save_cache_batch(files, directory_);
        for (std::size_t i = 0; i < jobs.size(); ++i) jobs[i].saved = files[i].saved;
    }
    void run() {
        std::array<Job, recovery_batch> batch;
        for (;;) {
            std::size_t count;
            {
                std::unique_lock lock(mutex_);
                ready_.wait(lock, [&] { return closing_ || !queue_.empty(); });
                if (queue_.empty()) return;
                const auto limit=queue_.front().bytes ? recovery_batch : batch_size;
                // Flush on idle, pressure, transition to the full index,
                // or session close. No delay on the calling thread.
                while (!closing_ && queue_.back().bytes && retained_<queue_limit/2 && queue_.size()<limit) {
                    const auto before=queue_.size();
                    if (!ready_.wait_for(lock,std::chrono::milliseconds(24),[&] {
                        return closing_ || before!=queue_.size();
                    })) break;
                }
                count = std::min(limit, queue_.size());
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

ReferenceIndex::StoredRun::StoredRun(const std::filesystem::path &file) : mapping(std::in_place,file) {
#ifdef _WIN32
    // An open mapped view on exFAT can block eviction despite FILE_SHARE_DELETE.
    // Release small files immediately. Keep large indexes demand-paged.
    if (mapping->valid() && mapping->size() && mapping->size()<=(64u<<10)) {
        const auto bytes=mapping->bytes();
        local.assign(bytes.begin(),bytes.end());
        mapping.reset();
    }
#endif
}

ReferenceIndex::ReferenceIndex() = default;
ReferenceIndex::~ReferenceIndex() = default;

void ReferenceIndex::expose(const std::shared_ptr<const StoredRun> &stored,
                            const std::shared_ptr<const xref::EncodedIndex> &index,std::uint32_t region) {
    const auto before=snapshot_.load();
    if (before && before->stored==stored && before->index==index && before->region==region) return;
    // Readers borrow exactly the verified body while the shared mapping
    // keeps it alive.
    const auto bytes=stored ? (region==UINT32_MAX ? stored->index_body : region_bytes_)
                            : std::span<const std::uint8_t>{};
    snapshot_.store(std::make_shared<const Snapshot>(Snapshot{stored,index,bytes,region}));
}

std::vector<std::uint32_t> ReferenceIndex::external_entries(const Image &image,std::uint32_t begin,
                                                             std::uint32_t end) const {
    if (end<=begin || end-begin>65536) return {};
    {
        std::lock_guard guard(reader_page_mutex_);
        for (const auto &page:entry_pages_)
            if (page.begin==begin && page.end==end) return page.roots;
    }
    const auto view=snapshot_.load();
    const bool region=view && view->region!=UINT32_MAX;
    if (!view || (region && ((begin>>xref::bucket_shift)!=view->region || ((end-1)>>xref::bucket_shift)!=view->region))) {
        if (xref::Request::pending() || background_.load()) xref::Request::entries_pending();
        return {};
    }
    const auto *ready=view->index.get();
    const auto bytes=view->bytes;
    // A split Win64 range can contain several entries that are reached
    // only by jumps from another runtime function. Seek past gaps in
    // the existing target index, without building or replaying a region.
    std::vector<std::uint32_t> entries;
    unsigned budget=512;
    for (auto ip=begin+1;ip<end;) {
        if (!budget--) return {};
        constexpr unsigned limit=64;
        auto refs=ready ? std::optional{ready->find(ip,limit,0,xref::Detail::Compact)} :
            xref::EncodedIndex::from_verified_disk(bytes,ip,limit,0,region,&image,xref::Detail::Compact);
        if (!refs || refs->limited || !refs->error.empty()) return {};
        bool entry=false;
        for (const auto &row:refs->lines) {
            const auto src=row.rva;
            if (src>=begin && src<end) continue;
            if (row.text=="call" || row.text=="indirect-call" || row.text=="indirect-jump") return {};
            if (row.text!="jump" && row.text!="branch") continue;
            const auto from=image.runtime_piece(src);
            if (!from || (from->begin<end && begin<from->end)) return {};
            ZydisDecodedInstruction branch;
            if (!intel_decoder().read(image.at(src,true),branch,nullptr) || branch.length>from->end-src ||
                !branch.raw.imm[0].is_relative || (branch.meta.category!=ZYDIS_CATEGORY_UNCOND_BR &&
                branch.meta.category!=ZYDIS_CATEGORY_COND_BR) || branch.mnemonic==ZYDIS_MNEMONIC_XBEGIN ||
                std::int64_t(src)+branch.length+branch.raw.imm[0].value.s!=ip) return {};
            entry=true;
        }
        if (entry) entries.push_back(ip);
        ip=std::max(ip+1,refs->xref_gap_end);
    }
    if (!entries.empty()) {
        std::lock_guard guard(reader_page_mutex_);
        entry_pages_[next_entry_page_++%entry_pages_.size()]={begin,end,entries};
    }
    return entries;
}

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
                                  std::uint32_t limit, std::uint32_t skip, xref::Detail detail, xref::Selection selection) {
    const auto id = target >> xref::bucket_shift;
    xref::Request::check();
    if (built_ && retry_full_ && std::chrono::steady_clock::now()>=retry_at_) {
        retry_full_=!built_->save(file);
        retry_at_=std::chrono::steady_clock::now()+std::chrono::seconds(1);
        xref::Request::check();
    }
    std::optional<XrefBuildLock> build_lock;
    if (!built_) {
        if (!file.empty()) {
            if (!stored_) {
                const auto open=[&] {
                    auto stored=std::make_shared<StoredRun>(file);
                    if (!stored->valid()) return false;
                    const auto directory=xref::EncodedIndex::checked_directory(stored->bytes());
                    if (directory.empty()) {
                        stored->index_body=xref::EncodedIndex::checked_index(stored->bytes());
                        if (stored->index_body.empty()) return false;
                    }
                    // Commit the owner and the verified view together.
                    stored_=std::move(stored);
                    directory_=directory;
                    return true;
                };
                if (!open()) {
                    build_lock.emplace(file);
                    xref::Request::check();
                    // A peer can publish between our first open and lock
                    // acquisition, even when the exclusive lock is uncontended.
                    if (open()) build_lock.reset();
                }
            }
            if (!directory_.empty()) {
                if (auto answer = xref::EncodedIndex::empty_region(directory_, id, detail)) return std::move(*answer);
            } else if (stored_) {
                if (auto answer = xref::EncodedIndex::from_verified_disk(stored_->index_body, target, limit, skip, false, &image, detail, selection)) {
                    expose(stored_,{});
                    return std::move(*answer);
                }
            }
            if (mapped_region_ != id) {
                const auto path=region_path(file,id);
                std::shared_ptr<StoredRun> next;
#ifdef _WIN32
                // A missing filename is a linear directory scan on exFAT.
                // Pay for one inventory only on a series of distinct regions.
                if (!region_hints_ && !directory_.empty() && published_.size()>=8)
                    region_hints_=std::make_unique<CacheRegionHints>(file.parent_path());
                if (!region_hints_ || region_hints_->probe(path))
#endif
                    next=std::make_shared<StoredRun>(path);
                auto checked=next && next->valid() ? xref::EncodedIndex::checked_region(next->bytes(),id)
                                                : std::span<const std::uint8_t>{};
                if (checked.empty() && !directory_.empty()) {
                    if (!archives_) archives_=std::make_unique<xref::RegionArchives>();
                    auto member=archives_->read(file,id);
                    if (!member.empty()) {
                        next=std::make_shared<StoredRun>(std::move(member));
                        checked=xref::EncodedIndex::checked_region(next->bytes(),id);
                    }
                }
                recovered_.reset();
                stored_region_=std::move(next);
                mapped_region_ = id;
                region_bytes_=checked;
            }
            if (!region_bytes_.empty()) {
                if (auto answer = xref::EncodedIndex::from_disk(region_bytes_, target, limit, skip, true, &image, detail, selection)) {
                    published_.insert(id);
                    expose(stored_region_,{},id);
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
                    auto prepared=std::make_unique<xref::SourceReplay>();
                    xref::EncodedIndex::prepare_replay(directory_,*prepared);
                    replay_=std::move(prepared);
                }
                if (auto recovered = xref::EncodedIndex::recover_region(directory_, image, id, replay_work_, replay_.get()))
                    recovered_ = std::make_shared<xref::EncodedIndex>(std::move(*recovered));
                if (!recovered_ && (!walked_region_ || (replay_ && replay_->storage_limited()))) {
                    // An unverified span still needs the normal reachable-code
                    // walk. Store only this region's edges during that walk.
                    // Repeated broad misses in a session share a full index.
                    xref::EncodedIndex exact;
                    collect<true>(image, exact, id);
                    if (exact.stats.stop != xref::Complete) return exact.find(target, limit, skip, detail, selection);
                    walked_region_ = true;
                    recovered_ = std::make_shared<xref::EncodedIndex>(std::move(exact));
                }
            }
            if (recovered_) {
                expose({},recovered_,id);
                publish(file, id, recovered_);
                return recovered_->find(target, limit, skip, detail, selection);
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
        if (index.stats.stop != xref::Complete) return index.find(target, limit, skip, detail, selection);
        if (!file.empty()) {
            regional_ = index.exceeds_disk_limit();
            if (!regional_) publisher_.reset();
            retry_full_=!regional_ && !index.save(file);
            xref::Request::check();
            if (!regional_ && !retry_full_) {
                auto stored=std::make_shared<StoredRun>(file);
                if (stored->valid()) {
                    stored->index_body=xref::EncodedIndex::checked_index(stored->bytes());
                    if (auto answer = xref::EncodedIndex::from_verified_disk(stored->index_body, target, limit, skip, false, &image, detail, selection)) {
                        stored_=std::move(stored);
                        expose(stored_,{});
                        return std::move(*answer);
                    }
                }
            }
        }
        built_ = std::make_shared<xref::EncodedIndex>(std::move(index));
        expose({},built_);
    }
    if (regional_) {
        if (!directory_saved_) directory_saved_ = built_->save_directory(file);
        publish(file, id, built_);
    }
    return built_->find(target, limit, skip, detail, selection);
}
} // namespace dfa::native
