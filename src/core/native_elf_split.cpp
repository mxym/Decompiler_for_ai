#include "native_image.hpp"
#include "native_decode.hpp"
#include "native_unwind.hpp"
#include "native_exception.hpp"
#include "native_noreturn.hpp"
#include <algorithm>

namespace dfa::native {
namespace {
using U32=std::uint32_t;
using Span=FunctionRegions::Span;
using Bytes=std::span<const std::uint8_t>;

struct UnwindState {
    unsigned base=7,offset=8; // DWARF RSP+8 at a normal SysV call entry.
    unsigned outgoing=0; // GNU argument area, independent of the CFA.
    bool inherited() const {return base!=7 || offset!=8;}
    std::array<std::uint16_t,16> saved{}; // distance below CFA in 8-byte slots
    bool operator==(const UnwindState &) const = default;
};

struct Rules {
    Bytes bytes;
    std::optional<unsigned> read(unsigned n=0) {
        unsigned value=0;
        for (unsigned i=0;i<4 && !bytes.empty();++i) {
            const auto next=bytes.front();
            bytes=bytes.subspan(1);
            if (n) {
                value|=unsigned(next)<<(8*i);
                if (i+1==n) return value;
            } else {
                value|=unsigned(next&127)<<(7*i);
                if (!(next&128)) return value;
            }
        }
        return {};
    }
};

// A cold partition has an independent FDE, but starts with the stack
// already set up by its caller. Match the entire saved-register layout
// at each edge. Unsupported expressions cannot establish ownership.
struct Frame {
    struct Row { U32 ip; UnwindState state; };
    std::vector<Row> rows;
    Span span;

    bool read(const Image &image,Span range,bool cold) {
        const auto fde=plain_elf_frame(image,range.first,range.second,true);
        if (!fde || !fde->standard_cfa || fde->program.empty()) return false;
        // Most outgoing edges are tail calls to ordinary ABI entries.
        const auto first=fde->program.front();
        if (cold && first!=0x0e && first!=0x0c && (first&0xc0)!=0x40 && (first<2 || first>4))
            return false;
        span=range;
        Rules rules{fde->program};
        std::array<UnwindState,8> saved;
        unsigned depth=0;
        rows.push_back({range.first,{}});
        while (!rules.bytes.empty()) {
            const unsigned op=rules.bytes.front();
            rules.bytes=rules.bytes.subspan(1);
            if (!op) continue;
            auto &row=rows.back();
            auto &state=row.state;
            if ((op&0xc0)==0x40 || (op>=2 && op<=4)) {
                const auto delta=op>=0x40 ? std::optional{op&63} : rules.read(1u<<(op-2));
                if (!delta || !*delta || *delta>range.second-row.ip) return false;
                rows.push_back({row.ip+*delta,state});
            } else if ((op&0xc0)==0x80 || (op&0xc0)==0xc0) {
                const auto reg=op&63;
                if (reg>=state.saved.size() || reg==7) return false;
                if (op>=0xc0) state.saved[reg]=0;
                else {
                    const auto slot=rules.read();
                    if (!slot || *slot<2 || *slot>UINT16_MAX) return false;
                    state.saved[reg]=static_cast<std::uint16_t>(*slot);
                }
            } else if (op==0x2e) { // DW_CFA_GNU_args_size
                const auto bytes=rules.read();
                if (!bytes || *bytes%8) return false;
                state.outgoing=*bytes;
            } else if (op==0x0a) {
                if (depth==saved.size()) return false;
                saved[depth++]=state;
            } else if (op==0x0b) {
                if (!depth) return false;
                state=saved[--depth];
            } else if (op>=0x0c && op<=0x0e) {
                if (op!=0x0e) {
                    const auto reg=rules.read();
                    if (!reg || (*reg!=6 && *reg!=7)) return false;
                    state.base=*reg;
                }
                if (op!=0x0d) {
                    const auto n=rules.read();
                    if (!n || *n<8 || *n%8) return false;
                    state.offset=*n;
                }
            } else return false;
        }
        if (depth) return false;
        if (!cold) return rows.front().state==UnwindState{};
        if (rows.front().state.inherited()) return true;
        // GCC may start the cold FDE just before a padding NOP and
        // install the inherited rules at the first actual landing pad.
        // A push or other prologue of equal length is a new frame.
        if (rows.front().state!=UnwindState{} || rows.size()<2 || !rows[1].state.inherited() ||
            rows[1].ip>=range.second || rows[1].ip-range.first>32) return false;
        for (U32 ip=range.first;ip<rows[1].ip;) {
            ZydisDecodedInstruction ins;
            if (!intel_decoder().read(image.at(ip,true),ins,nullptr) || ins.length>rows[1].ip-ip ||
                ins.mnemonic!=ZYDIS_MNEMONIC_NOP || !image.loader_unchanged(ip,ins.length)) return false;
            ip+=ins.length;
        }
        return true;
    }

    bool contains(std::int64_t ip) const { return ip>=span.first && ip<span.second; }
    const UnwindState &at(U32 ip) const {
        return std::prev(std::upper_bound(rows.begin(),rows.end(),ip,
            [](U32 at,const Row &row){return at<row.ip;}))->state;
    }
};

// Decode the two ranges separately. Their distance can be much larger
// than either function. A CFI row or a cross edge in the middle of an
// instruction invalidates the entire proof.
struct Piece : Frame {
    std::vector<std::uint8_t> starts;

    bool instruction(U32 ip) const { return (starts[ip-span.first]&1)!=0; }
    bool scan(const Image &image,const Frame *other,std::vector<U32> &seeds) {
        const auto [first,end]=span;
        if (!image.readonly_section(first,end-first,true) || !image.contiguous_code(first,end-first)) return false;
        const auto bytes=image.at(first,true);
        if (bytes.size()<end-first) return false;
        starts.resize(end-first);
        bool inherited=false;
        for (auto ip=first;ip<end;) {
            ZydisDecodedInstruction ins;
            if (!intel_decoder().read(bytes.subspan(ip-first,end-ip),ins,nullptr)) return false;
            starts[ip-first]=1;
            const auto after=ip+ins.length;
            const auto cat=ins.meta.category;
            if (other && ins.raw.imm[0].is_relative &&
                (cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR || cat==ZYDIS_CATEGORY_CALL)) {
                const auto dest=std::int64_t(after)+ins.raw.imm[0].value.s;
                if (other->contains(dest)) {
                    if (cat==ZYDIS_CATEGORY_CALL || seeds.size()>=4096) return false;
                    const auto target=static_cast<U32>(dest);
                    const auto &state=at(ip);
                    if (state!=other->at(target)) return false;
                    // A trap before the prologue can share a partition
                    // with other arms. Require a non-entry witness too.
                    inherited|=state.inherited();
                    seeds.push_back(target);
                }
            }
            ip=after;
        }
        for (auto &row:rows)
            if (row.ip<end && !instruction(row.ip)) return false;
        return !other || inherited;
    }

    // Only direct branches out of the primary range are roots. A
    // syntactic jump back after a RET cannot establish a connection.
    bool returns_to(const Image &image,const Piece &hot,std::vector<U32> &work,
                    const ExceptionPaths *language,bool consecutive=false) {
        NoReturnCalls calls(image);
        const auto [first,end]=span;
        const auto bytes=image.at(first,true).first(end-first);
        bool rejoined=false,terminal=false,unresolved=false;
        while (!work.empty()) {
            auto ip=work.back();
            work.pop_back();
            while (true) {
                if (ip<first || ip>=end || !instruction(ip)) return false;
                auto &mark=starts[ip-first];
                if (mark==3) break;
                mark=3;
                ZydisDecodedInstruction ins;
                if (!intel_decoder().read(bytes.subspan(ip-first),ins,nullptr)) return false;
                const auto after=ip+ins.length;
                const auto cat=ins.meta.category;
                if (cat==ZYDIS_CATEGORY_RET) {
                    if (at(ip).base!=7 || at(ip).offset!=8) return false;
                    unresolved=true;
                    break;
                }
                if (undefined_opcode(ins.mnemonic)) break;
                if (language && cat==ZYDIS_CATEGORY_CALL) {
                    // The only return to the hot epilogue may be via a
                    // landing pad, not via ordinary fall-through.
                    const auto &paths=language->paths;
                    auto it=std::lower_bound(paths.begin(),paths.end(),ip,
                        [](const auto &p,U32 pc){return p.end<=pc;});
                    if (it!=paths.end() && it->begin<after) {
                        if (it->begin>ip || after>it->end || !contains(it->entry) ||
                            !instruction(it->entry)) return false;
                        work.push_back(it->entry);
                    }
                    std::optional<U32> target;
                    if (ins.raw.imm[0].is_relative) {
                        const auto dest=std::int64_t(after)+ins.raw.imm[0].value.s;
                        if (dest<0 || dest>=image.pe.image_size) return false;
                        target=static_cast<U32>(dest);
                    }
                    if (calls.stops(ip,target)) {terminal=true; break;}
                }
                if (cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR) {
                    // A nested table cannot establish a return edge.
                    // Leave it to normal switch discovery once another
                    // path has independently connected the two FDEs.
                    if (!ins.raw.imm[0].is_relative) {unresolved=true; break;}
                    const auto dest=std::int64_t(after)+ins.raw.imm[0].value.s;
                    if (contains(dest)) work.push_back(static_cast<U32>(dest));
                    else if (!hot.contains(dest) || dest==hot.span.first) {
                        // A tail transfer after a full pop sequence may
                        // retain stale unwind slots below RSP. It cannot
                        // prove membership or a normal rejoin.
                        if (dest<0 || dest>=image.pe.image_size || at(ip).base!=7 || at(ip).offset!=8 ||
                            cat!=ZYDIS_CATEGORY_UNCOND_BR) return false;
                        const auto target=image.function_range(static_cast<U32>(dest));
                        if (!target || target->first!=dest) return false;
                        unresolved=true;
                    } else {
                        const auto join=static_cast<U32>(dest);
                        if (!hot.instruction(join) || at(ip)!=hot.at(join)) return false;
                        rejoined=true;
                    }
                    if (cat==ZYDIS_CATEGORY_UNCOND_BR) break;
                } else if (cat==ZYDIS_CATEGORY_INTERRUPT || cat==ZYDIS_CATEGORY_SYSRET ||
                           cat==ZYDIS_CATEGORY_SYSTEM || cat==ZYDIS_CATEGORY_SYSCALL) return false;
                ip=after;
            }
        }
        // Terminal cold arms have no ordinary edge back. Require the
        // adjacent FDE emitted under the same CIE, an inherited CFA,
        // actual branches and a verified non-returning call.
        return rejoined || (consecutive && terminal && !unresolved);
    }
};

bool corroborated(const Image &image,Span a,Span b) {
    Piece hot,cold;
    std::vector<U32> seeds;
    if (!cold.read(image,b,true) || !hot.read(image,a,false) ||
        !hot.scan(image,&cold,seeds) || seeds.empty() || !cold.scan(image,nullptr,seeds)) return false;
    const auto first=elf_eh_frame(image,a.first,a.second),second=elf_eh_frame(image,b.first,b.second);
    if (!first && !second) return cold.returns_to(image,hot,seeds,nullptr);
    if (!first || !second || first->personality!=second->personality || first->indirect!=second->indirect ||
        first->lsda==second->lsda) return false;
    const auto paths=elf_exception_paths(image,b.first,b.second);
    return paths.format=="ELF LSDA" && elf_exception_paths(image,a.first,a.second).format=="ELF LSDA" &&
           cold.returns_to(image,hot,seeds,&paths,second->previous==first->begin);
}
} // namespace

// Handlers enumerate the physical LSDA of the selected FDE. For body
// and call-site queries include an associated cold FDE only when a
// matching inherited frame and an actual rejoin prove the relationship.
// Keep the original protected PC ranges, not a single interval spanning
// unrelated functions between the two pieces.
ExceptionPaths elf_body_paths(const Image &image,U32 entry,U32 end) {
    auto out=elf_exception_paths(image,entry,end);
    if (out.format!="ELF LSDA" || end<=entry || end-entry>192*1024) return out;
    const auto code=image.at(entry,true);
    if (code.size()<end-entry || !image.contiguous_code(entry,end-entry)) return out;
    FunctionRegions regions{image,{entry,end},true};
    for (auto ip=entry;ip<end;) {
        ZydisDecodedInstruction ins;
        if (!intel_decoder().read(code.subspan(ip-entry,end-ip),ins,nullptr)) return out;
        ip+=ins.length;
        if (!ins.raw.imm[0].is_relative || (ins.meta.category!=ZYDIS_CATEGORY_COND_BR &&
            ins.meta.category!=ZYDIS_CATEGORY_UNCOND_BR)) continue;
        const auto dest=std::int64_t(ip)+ins.raw.imm[0].value.s;
        if (dest<0 || dest>=image.pe.image_size || (dest>=entry && dest<end)) continue;
        regions.locate(static_cast<U32>(dest),true);
    }
    if (!regions.pieces.empty()) {
        for (const auto &[lo,hi]:regions.pieces) {
            auto cold=elf_exception_paths(image,lo,hi);
            if (cold.format!="ELF LSDA" || cold.paths.empty()) continue;
            out.cleanup_only&=cold.cleanup_only;
            out.paths.insert(out.paths.end(),std::make_move_iterator(cold.paths.begin()),
                             std::make_move_iterator(cold.paths.end()));
        }
        std::ranges::sort(out.paths,{},&ExceptionPaths::Path::begin);
    }
    return out;
}

bool FunctionRegions::linked_elf_frame(Span other) {
    const auto [entry,end]=initial;
    if ((entry<other.second && other.first<end) || end-entry>192*1024 ||
        other.second-other.first>32*1024 || pieces.size()>=4 || unrelated.size()>=16 ||
        std::find(unrelated.begin(),unrelated.end(),other.first)!=unrelated.end()) return false;
    // Both endpoints are runtime ranges. Never reuse a successful lookup
    // for a fragment, a guessed size, or a different file.
    if (image.function_range(entry)!=initial) return false;
    const auto key=(std::uint64_t(entry)<<32)|other.first;
    auto &cache=image.symbols->split_frames;
    auto &slot=cache[((entry>>4)^other.first)%cache.size()];
    if (slot.load(std::memory_order_relaxed)==key) return true;
    if (!corroborated(image,initial,other)) {
        unrelated.push_back(other.first);
        return false;
    }
    slot.store(key,std::memory_order_relaxed);
    return true;
}

// A query may start at a switch inside a cold FDE with no earlier visit
// to the main function. Search only this FDE for direct rejoin edges and
// verify each candidate in the forward direction. A previous query alone
// cannot choose the parent when a fragment has more than one owner.
std::optional<Span> primary_elf_frame(const Image &image,U32 entry,U32 end) {
    if (!image.is_elf() || end<=entry || end-entry>32*1024) return {};
    auto &cache=image.symbols->split_parents;
    auto &slot=cache[(entry^(entry>>8))%cache.size()];
    const auto key=slot.load(std::memory_order_relaxed);
    if (key && key>>32==entry) return image.function_range(static_cast<U32>(key));
    const Span cold{entry,end};
    Frame frame;
    if (!frame.read(image,cold,true)) return {};
    const auto bytes=image.at(entry,true);
    if (bytes.size()<end-entry || !image.contiguous_code(entry,end-entry)) return {};
    std::optional<Span> parent;
    std::array<Span,8> tried;
    unsigned count=0;
    if (const auto lang=elf_eh_frame(image,entry,end);lang && lang->previous!=UINT32_MAX) {
        if (const auto prev=image.function_range(lang->previous);prev && prev->first==lang->previous) {
            tried[count++]=*prev;
            FunctionRegions candidate{image,*prev,true};
            if (candidate.linked_elf_frame(cold)) parent=*prev;
        }
    }
    for (auto ip=entry;ip<end;) {
        ZydisDecodedInstruction ins;
        if (!intel_decoder().read(bytes.subspan(ip-entry,end-ip),ins,nullptr)) return {};
        ip+=ins.length;
        if (!ins.raw.imm[0].is_relative || (ins.meta.category!=ZYDIS_CATEGORY_COND_BR &&
            ins.meta.category!=ZYDIS_CATEGORY_UNCOND_BR)) continue;
        const auto dest=std::int64_t(ip)+ins.raw.imm[0].value.s;
        if (dest<0 || dest>=image.pe.image_size || frame.contains(dest) ||
            std::any_of(tried.begin(),tried.begin()+count,[&](auto span){
                return dest>=span.first && dest<span.second;
            })) continue;
        const auto range=image.function_range(static_cast<U32>(dest));
        if (!range || range->first==dest) continue;
        if (count==tried.size()) return {};
        tried[count++]=*range;
        FunctionRegions primary{image,*range,true};
        if (!primary.linked_elf_frame(cold)) continue;
        if (parent) return {};
        parent=range;
    }
    if (parent) slot.store((std::uint64_t(entry)<<32)|parent->first,std::memory_order_relaxed);
    return parent;
}
} // namespace dfa::native
