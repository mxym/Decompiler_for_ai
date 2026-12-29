#pragma once
#include "search_blocks.hpp"
#include "search_captured.hpp"
#include "search_gpu_batch.hpp"
#include "session_search.hpp"
#include "search_selection.hpp"
#include "native_image.hpp"
#include <algorithm>
#include <list>
#include <map>

namespace dfa::search_detail {
// SessionSearch caches results by physical file interval. Never insert
// stitched data into that cache. Only the foreground advances the cursors
// for non-overlapping matches and translates their RVAs into file offsets.
struct CapturedRegion {
    SearchSelection view;
    CapturedPlan plan;
    explicit CapturedRegion(SearchSelection selection) : view(std::move(selection)),plan(view) {}
};

struct CapturedIndex {
    CapturedLayout layout;
    std::optional<ParallelSearch> pool;
    // Only the module and its validated, disjoint PE sections can enter
    // here. Their plans are bounded by the capture, even when the caller
    // alternates among many sections. Numeric file ranges stay separate.
    std::map<std::string,CapturedRegion,std::less<>> regions;
    std::list<CapturedMisses> history;
    // The background queue borrows layout. Join it before releasing layout.
    LiteralIndex literals;
    explicit CapturedIndex(const DumpModule &module) : layout(module) {}
    CapturedRegion *find(std::string_view name) {
        const auto it=regions.find(name);
        return it==regions.end() ? nullptr : &it->second;
    }
    CapturedMisses *prior(std::string_view word) {
        if (word.size()>(16u<<10)) return nullptr;
        const auto i=std::ranges::find(history,word,&CapturedMisses::word);
        if (i!=history.end()) history.splice(history.begin(),history,i);
        else {
            history.emplace_front(word);
            if (history.size()>64) history.pop_back();
        }
        return &history.front();
    }
};

struct CapturedSearch {
    // A forced device scan used to upload each isolated page separately.
    // Probe a contiguous batch of captured bytes instead. Artificial hits
    // across holes and dense batches are verified in the ordered CPU pass.
    struct DeviceProbe {
        GpuPatterns patterns;
        std::vector<GpuPatterns::Hit> hits;
        std::vector<std::uint8_t> packed;
        std::size_t first=0,end=0;
        std::uint64_t mask=0;
        DeviceProbe(const Pattern &narrow,const Pattern &wide,bool fold)
            : patterns(*gpu::Device::get(GpuMode::On),{&narrow,&wide},fold,nullptr) {}
        std::uint64_t candidates(const CapturedLayout &layout,std::span<const std::uint8_t> data,
            std::size_t origin,std::size_t total,std::size_t begin,std::size_t stop,std::size_t ahead,
            std::uint64_t eligible,std::span<const CapturedPlan::Starts> bounds) {
            if (begin<end) return eligible&(mask>>(begin-first));
            first=begin;
            end=stop;
            mask=0;
            if (!eligible) return 0;
            constexpr auto step=CapturedPlan::step;
            const auto skip=std::countr_zero(eligible);
            const auto last=std::min(stop,begin+std::bit_width(eligible));
            const auto lo=(begin+skip)*step+(bounds.empty() ? 0 : bounds[skip].lo);
            const auto hi=bounds.empty() ? std::min(last*step,total) : (last-1)*step+bounds[last-begin-1].hi;
            const auto starts=hi-lo,length=starts+std::min(ahead,total-hi);
            if (!bounds.empty() && last>begin+skip+1) {
                // Preserve the original right overlap of each range. A hit
                // starting in the copied overlap belongs to neither slice.
                struct Slice { std::size_t pos,starts,bytes,at; std::uint64_t bit; };
                std::array<Slice,CapturedPlan::batch> slices;
                std::size_t size=0,count=0;
                for (auto bits=eligible;bits;bits&=bits-1) {
                    const auto i=std::countr_zero(bits);
                    const auto pos=(begin+i)*step+bounds[i].lo;
                    const auto n=bounds[i].hi-bounds[i].lo;
                    const auto bytes=n+std::min(ahead,total-pos-n);
                    slices[count++]={pos,n,bytes,size,UINT64_C(1)<<i};
                    size+=bytes;
                }
                // Upload a dense window directly. Compact only when the
                // saved transfer pays for a second host-side copy.
                if (size<length/2) {
                    const auto retry=[&] { mask=eligible; return mask; };
                    try { packed.resize(size); }
                    catch (const std::bad_alloc &) { return retry(); }
                    const auto parts=std::span(slices).first(count);
                    for (const auto &s:parts) {
                        const auto data_part=layout.filter_bytes(data,origin+s.pos,s.bytes);
                        if (data_part.size()!=s.bytes) return retry();
                        std::memcpy(packed.data()+s.at,data_part.data(),s.bytes);
                    }
                    if (!patterns.scan(packed,size,hits)) return retry();
                    // GpuPatterns delivers sorted starts. Keep only starts
                    // in the original intervals, including at a shared edge.
                    auto part=parts.begin();
                    for (auto hit:hits) {
                        while (part!=parts.end() && hit[0]>=part->at+part->starts) ++part;
                        if (part==parts.end()) break;
                        if (hit[0]>=part->at) mask|=part->bit;
                    }
                    return mask;
                }
            }
            const auto bytes=layout.filter_bytes(data,origin+lo,length);
            if (bytes.size()!=length || !patterns.scan(bytes,starts,hits)) mask=eligible;
            else for (auto hit:hits) mask|=UINT64_C(1)<<((lo+hit[0])/step-begin);
            return mask&eligible;
        }
    };
    CapturedIndex &index;
    const SearchSelection &view;
    CapturedPlan &plan;
    std::size_t origin;
    CapturedWindow block;
    CapturedOrder order;
    Pattern narrow,wide;
    std::optional<TextQuery> text;
    LiteralQuery literal;
    std::optional<DeviceProbe> device;
    CapturedMisses *prior=nullptr;
    std::string_view encoding;
    bool fold,learn=false,sweep=false;
    std::size_t cursor=0,chunk=0,remaining=0;
    std::array<std::size_t,2> next{};
    std::array<std::size_t,3> text_next{};
    CapturedSearch(CapturedIndex &index,CapturedRegion &region,std::string_view word,bool ignore_case,GpuMode mode,
                   std::size_t occupied,bool big,bool little)
        : index(index),view(region.view),plan(region.plan),origin(index.layout.position(view.rvas.front())),
          narrow(word,ignore_case,false),wide(word,ignore_case,true,true),
          literal(word,narrow,wide),
          encoding(std::ranges::all_of(word,[](unsigned char c){return c<128;}) ? "ascii" : "utf8"),
          fold(ignore_case) {
        if (big || little || !ascii_text(word)) {
            text.emplace(word,fold,big,little);
            // The pair's masks and cached misses do not cover additional
            // byte orders or variable-width case-equivalent spellings.
            literal={};
            return;
        }
        if (mode==GpuMode::On && view.ordered_runs && std::max(narrow.size(),wide.size())<=plan.step)
            device.emplace(narrow,wide,fold);
        if (device || plan.chunks.size()>=16) prior=index.prior(word);
        if (literal.active()) {
            index.literals.collect();
            const auto budget=SessionSearch::literal_budget(SessionSearch::ReadMode::Parallel);
            sweep=!device && plan.total>=ParallelSearch::window_size && search_workers()>1;
            learn=(plan.seen || sweep) && budget>occupied && index.literals.admit(origin,origin+plan.total,budget-occupied);
        }
    }

    // Selection chunks can straddle module filter boundaries. A single
    // surviving start anywhere in a chunk is enough to retain the chunk.
    std::uint64_t eligible(std::size_t begin,std::size_t end,std::span<CapturedPlan::Starts> bounds) const {
        const auto start=origin+begin*plan.step,finish=origin+std::min(end*plan.step,plan.total);
        std::uint64_t mask=0;
        index.literals.select(literal,start,finish,[&](auto lo,auto hi) {
            const auto first=(lo-start)/plan.step,last=(hi-1-start)/plan.step;
            // The module's mask grid need not line up with this section.
            // Keep only the outer bounds in a worker chunk. Any interior
            // gap is harmless and the exact comparison still has its halo.
            if (!bounds.empty()) for (auto i=first;i<=last;++i) {
                const auto base=start+i*plan.step;
                if (!(mask&(UINT64_C(1)<<i))) bounds[i].lo=std::max(lo,base)-base;
                bounds[i].hi=std::min(hi-base,plan.step);
            }
            mask|=(UINT64_MAX<<first)&(UINT64_MAX>>(63-last));
        });
        return mask;
    }

    // After a short foreground probe, compare independent candidate starts.
    // A worker may see an overlapping match. Return to the ordered scan there.
    std::size_t first(std::span<const std::uint8_t> data,std::size_t ahead) {
        // Ignore overlap suppression here. A section can start in the
        // middle of a match that suppressed another occurrence elsewhere.
        const std::array<std::size_t,2> empty{};
        const auto matches=[&](std::span<const std::uint8_t> bytes,std::size_t starts) {
            if (text) return text->candidate(bytes,starts);
            return visit_pair(bytes,0,0,starts,{&narrow,&wide},empty,fold,
                              [](unsigned,std::size_t){return true;});
        };
        const bool filtered=literal.active() && index.literals.bytes();
        std::array<CapturedPlan::Starts,CapturedPlan::batch> starts;
        const auto bounds=std::span(starts).first(filtered ? plan.batch : 0u);
        for (auto begin=chunk;begin<plan.chunks.size();) {
            if (prior) {
                const auto through=prior->through(origin+begin*plan.step);
                if (through>=origin+plan.total) return plan.chunks.size();
                begin=(through-origin)/plan.step;
            }
            // One foreground page for the first device answer. The mask
            // allows later probes to cover more chunks in one transfer.
            const auto count=!device || (filtered && begin) ? plan.batch : ((begin ? 4u : 1u)<<20)/plan.step;
            const auto end=device && begin<device->end ? device->end : std::min(begin+count,plan.chunks.size());
            const auto allow=filtered ? eligible(begin,end,bounds) : UINT64_MAX;
            const auto mask=device ? device->candidates(index.layout,data,origin,plan.total,begin,end,ahead,allow,bounds) :
                plan.candidates(index.pool,view,data,ahead,begin,true,matches,allow,bounds);
            const auto stop=mask ? begin+std::countr_zero(mask) : end;
            // A large CPU sweep can prepare the next query while the
            // foreground advances. Leave early answers and device-only
            // probes alone until the caller revisits those chunks.
            const auto ready=sweep && stop>=plan.batch ? stop : std::min(stop,plan.seen);
            if (learn && begin<ready) {
                try {
                    index.literals.observe_capture(data,index.layout,origin,plan.total,begin*plan.step,
                                                   std::min(ready*plan.step,plan.total),literal.kind);
                } catch (const std::bad_alloc &) { learn=false; }
                catch (const std::system_error &) { learn=false; }
            }
            plan.seen=std::max(plan.seen,stop);
            if (mask) return stop;
            begin=end;
        }
        return plan.chunks.size();
    }

    void page(NativeAnswer &out,const native::Image &image,unsigned limit) {
        const auto data=image.bytes;
        const auto ahead=text ? text->ahead() : std::max(narrow.width(),wide.width())-1;
        constexpr auto per_page=(1u<<20)/CapturedPlan::step;
        const auto probe_end=chunk+per_page;
        for (;;) {
            if (cursor==block.starts) {
                std::size_t prefix=0;
                if (!remaining) {
                    if (chunk==plan.chunks.size()) return;
                    if (!out.hits.empty() && chunk%per_page==0) {
                        out.limited=true;
                        return;
                    }
                    if (out.hits.empty() && (device || (chunk>=probe_end && plan.chunks.size()-chunk>=16 &&
                        ahead<=CapturedPlan::step && search_workers()>1))) {
                        const auto pos=first(data,ahead);
                        if (prior && pos>chunk)
                            prior->remember(origin+chunk*plan.step,origin+std::min(pos*plan.step,plan.total),
                                            origin+plan.total,index.layout.total,ahead);
                        chunk=pos;
                        if (chunk==plan.chunks.size()) return;
                    }
                    const auto &part=plan.chunks[chunk++];
                    prefix=part.seek(block,view,wide_context);
                    remaining=part.size+prefix;
                }
                if (!block.read(view,data,ahead+wide_context,remaining)) return;
                remaining-=block.starts;
                cursor=prefix;
            }
            const auto record=[&](std::size_t pos,std::size_t rva,std::size_t size,std::string_view name) {
                if (out.hits.size()==limit) {
                    cursor=pos;
                    out.limited=true;
                    return true;
                }
                const auto offset=view.offset(rva);
                const bool mapped=out.native_hits && (view.unique_offsets ?
                    !image.physical_at(static_cast<std::uint32_t>(rva)).empty() : image.from_offset(offset).has_value());
                out.hits.push_back({offset,name,mapped});
                auto &hit=out.hits.back();
                hit.size=static_cast<std::uint32_t>(size);
                // Even if the physical offset aliases a different section,
                // the selected RVA still delimits the context we may show.
                hit.rva=static_cast<std::uint32_t>(rva);
                return false;
            };
            if (text) {
                auto eligible=text_next;
                for (auto &p:eligible) p=std::max(p,block.base)-block.base;
                if (text->visit(block.bytes,cursor,block.starts,[&](auto pos,auto size,auto name,unsigned kind) {
                    if (record(pos,block.base+pos,size,name)) return true;
                    text_next[kind]=block.base+pos+size;
                    if (kind) text_next[3-kind]=text_next[kind];
                    return false;
                },eligible,order.at(view,data,block.base))) return;
            } else {
                const auto deliver=[&](unsigned k,std::size_t pos) {
                    auto rva=block.base+pos;
                    auto size=(k ? wide : narrow).size();
                    std::string_view name=k ? std::string_view("utf16le") : encoding;
                    if (k && wide.projected()) {
                        const auto found=wide_payload(block.bytes,pos,size,order.at(view,data,block.base));
                        if (found) rva=block.base+found.at;
                        if (!found || rva<next[k]) return false;
                        name=found.encoding(true);
                        size=found.size;
                    }
                    if (record(pos,rva,size,name)) return true;
                    next[k]=rva+size;
                    return false;
                };
                if (visit_pair(block.bytes,block.base,cursor,block.starts,{&narrow,&wide},next,fold,deliver)) return;
            }
            cursor=block.starts;
        }
    }
};

} // namespace dfa::search_detail
