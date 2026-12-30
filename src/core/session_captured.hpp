#pragma once
#include "search_blocks.hpp"
#include "search_captured.hpp"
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
    CapturedIndex &index;
    const SearchSelection &view;
    CapturedPlan &plan;
    std::size_t origin;
    CapturedWindow block;
    CapturedOrder order;
    Pattern narrow,wide;
    std::optional<TextQuery> text;
    LiteralQuery literal;
    CapturedMisses *prior=nullptr;
    std::string_view encoding;
    bool fold,learn=false,sweep=false;
    std::size_t cursor=0,chunk=0,remaining=0;
    std::array<std::size_t,2> next{};
    std::array<std::size_t,3> text_next{};
    CapturedSearch(CapturedIndex &index,CapturedRegion &region,std::string_view word,bool ignore_case,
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
        if (plan.chunks.size()>=16) prior=index.prior(word);
        if (literal.active()) {
            index.literals.collect();
            const auto budget=SessionSearch::literal_budget(SessionSearch::ReadMode::Parallel);
            sweep=plan.total>=ParallelSearch::window_size && search_workers()>1;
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
            const auto end=std::min(begin+plan.batch,plan.chunks.size());
            const auto allow=filtered ? eligible(begin,end,bounds) : UINT64_MAX;
            const auto mask=plan.candidates(index.pool,view,data,ahead,begin,true,matches,allow,bounds);
            const auto stop=mask ? begin+std::countr_zero(mask) : end;
            // A large CPU sweep can prepare the next query while the
            // foreground advances. Leave early answers alone until the
            // caller revisits those chunks.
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
                    if (out.hits.empty() && (chunk>=probe_end && plan.chunks.size()-chunk>=16 &&
                        ahead<=CapturedPlan::step && search_workers()>1)) {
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
