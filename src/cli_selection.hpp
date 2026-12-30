#pragma once
#include "cli_discovery.hpp"
#include "cli_listing.hpp"
#include <deque>
#include <memory>
#include <unordered_map>

namespace dfa::cli {
inline bool decimal_token(std::string_view text) {
    return !text.empty() && text.find_first_not_of("0123456789")==text.npos;
}
// Resolve the assembly view before validating addresses, limits or handles.
// The same dispatch runs on argv, each batch row and each session command.
inline std::string assembly_view(NativeMode &mode,std::string_view &target) {
    using M=NativeMode;
    if (mode!=M::Assembly) return {};
    if (target.starts_with("func:")) {
        target.remove_prefix(5);
        mode=M::FunctionAssembly;
        if (target.empty() || target=="all" || target.starts_with("section:") ||
            target.starts_with("linear:") || target.find("..")!=target.npos)
            return "expected func:ADDR[,ADDR...]";
    } else if (target.starts_with("section:")) {
        mode=M::LinearAssembly;
        const auto name=target.substr(8);
        // The linear reader also accepts addresses. Do not reinterpret a
        // missing section as an entry, an all-sections cursor or a number.
        if (name.empty() || name=="-" || name=="entry" || name=="all" ||
            name.find_first_of("@,:![]")!=name.npos || name.find("..")!=name.npos ||
            name.starts_with("0x") || name.starts_with("0X") || name.front()=='+' ||
            name.starts_with("sub_") || name.starts_with("fn_") || name.starts_with("image+") ||
            (name.starts_with('L') && name.find_first_not_of("0123456789abcdefABCDEF",1)==name.npos) ||
            name.find_first_not_of("0123456789abcdefABCDEF")==name.npos)
            return "expected an unambiguous section name";
    } else if (target.starts_with("linear:")) {
        target.remove_prefix(7);
        mode=M::LinearAssembly;
        if (target.empty() || target.find("..")!=target.npos ||
            !(target=="entry" || target.starts_with('@') || target.starts_with('+') ||
              target.starts_with("0x") || target.starts_with("0X") ||
              target.find_first_not_of("0123456789abcdefABCDEF")==target.npos ||
              target.starts_with("rva:") || target.starts_with("dec:") || target.starts_with("va:") ||
              target.starts_with("off:") || target.starts_with("sym:") || target.starts_with("name:") ||
              target.starts_with("export:") || target.starts_with("sub_") || target.starts_with("fn_") ||
              target.starts_with("image+") || (target.starts_with('L') && target.size()>1 &&
                  target.find_first_not_of("0123456789abcdefABCDEF",1)==target.npos)))
            return "expected linear:ADDR, linear:sym:NAME or section:NAME";
    } else if (target=="all" || target.starts_with("all@") || target.starts_with("section@")) {
        mode=M::LinearAssembly;
    } else if (!target.starts_with("sym:") && !target.starts_with("export:") && !target.starts_with("name:")) {
        const auto split=target.find("..");
        if (split!=target.npos) {
            if (!split || split+2==target.size() || target.find("..",split+2)!=target.npos)
                return "expected START..END with an exclusive end";
            mode=M::LinearAssembly;
        } else if (target.starts_with('.')) return "use section:NAME for a section";
    }
    return {};
}
// An unmatched section can fall back to a symbol in the native linear
// reader. Reject that ambiguity before writing any rows, even for "all".
inline std::string select_section(const SessionLookup &lookup,NativeRequest &q) {
    if (q.mode!=NativeMode::LinearAssembly || !q.location.starts_with("section:")) return {};
    q.location.remove_prefix(8);
    if (lookup({NativeMode::Bytes,q.location,1,0,{}}).error.empty())
        return "section name also resolves as an address, use an explicit START..END range";
    return {};
}
template<class N>
bool parse_decimal(std::string_view text,N &n) {
    if (text.empty()) return false;
    const auto r=std::from_chars(text.data(),text.data()+text.size(),n);
    return r.ec==std::errc{} && r.ptr==text.data()+text.size();
}
inline std::size_t separator(std::string_view input) {
    for (std::size_t at=0;;) {
        at=input.find_first_of(",.",at);
        if (at==input.npos || input[at]==',' || input.substr(at).starts_with("..")) return at;
        ++at;
    }
}
inline std::string explicit_address(std::string_view input,NativeMode mode) {
    if (uses_filter(mode) || mode==NativeMode::Search || mode==NativeMode::SearchNext) return {};
    if (mode==NativeMode::LinearAssembly && (input.starts_with("all@") || input.starts_with("section@")))
        input.remove_prefix(input.find('@')+1);
    for (const auto prefix:{std::string_view("direct:"),std::string_view("caller:"),std::string_view("call:"),
                            std::string_view("func:"),std::string_view("pc:"),std::string_view("context:"),
                            std::string_view("layout:"),std::string_view("slice:back:"),std::string_view("slice:forward:")})
        if (input.starts_with(prefix)) { input.remove_prefix(prefix.size()); break; }
    while (!input.empty()) {
        const auto end=separator(input);
        const auto token=input.substr(0,end);
        const auto number=token.substr(0,token.find('['));
        if (decimal_token(number))
            return "ambiguous numeric address: use 0x"+std::string(number)+" or dec:"+std::string(number);
        if (end==input.npos || (input[end]==',' && mode!=NativeMode::FunctionAssembly)) break;
        input.remove_prefix(end+(input[end]==',' ? 1u : 2u));
    }
    return {};
}

// A v1 process still accepts hexadecimal addresses without a prefix. Retain
// exact membership of every protected decimal value, independently of page
// count. Start with a few offsets per page and only allocate a 512-byte
// bitmap for a dense page. V2 needs no history.
class DecimalAddresses {
    struct Page {
        using Bits=std::array<std::uint64_t,64>;
        std::unique_ptr<Bits> dense;
        std::array<std::uint16_t,12> sparse;
        unsigned count=0;
        bool contains(unsigned i) const {
            if (dense) return ((*dense)[i>>6]>>(i&63))&1;
            return std::find(sparse.begin(),sparse.begin()+count,i)!=sparse.begin()+count;
        }
        void set(unsigned i) { (*dense)[i>>6]|=UINT64_C(1)<<(i&63); }
        void insert(unsigned i) {
            if (!dense) {
                if (contains(i)) return;
                if (count<sparse.size()) {
                    sparse[count++]=static_cast<std::uint16_t>(i);
                    return;
                }
                dense=std::make_unique<Bits>();
                for (auto offset:sparse) set(offset);
            }
            set(i);
        }
    };
    std::unordered_map<std::uint64_t,Page> blocks_;
public:
    void insert(std::uint64_t n) {
        if (n>=10) blocks_[n>>12].insert(static_cast<unsigned>(n&4095));
    }
    bool contains(std::uint64_t n) const {
        const auto it=blocks_.find(n>>12);
        return it!=blocks_.end() && it->second.contains(static_cast<unsigned>(n&4095));
    }
};

class SessionAddresses {
    using M=NativeMode;
    struct Address {
        std::uint64_t n;
        std::string_view prefix;
        std::uint32_t entry=UINT32_MAX;
        std::uint32_t state=0;
        bool verified_reader=false;
        std::uint32_t captured=UINT32_MAX;
    };
    struct Frame {
        std::vector<Address> rows;
        unsigned outline_rows=0;
        std::uint32_t state_origin=UINT32_MAX;
        std::uint64_t owner=0;
        std::optional<std::uint32_t> ref;
        bool fragment=false, offsets=false, directory=false, sites=false;
    };
    struct IssuedPage {
        std::uint64_t first;
        std::shared_ptr<const Frame> frame;
    };
    struct Pool {
        std::string_view prefix;
        std::uint64_t next=1;
        std::deque<IssuedPage> pages{};
        HandleRange issue(const std::shared_ptr<const Frame> &page) {
            if (page->rows.empty()) return {};
            const auto first=next;
            pages.push_back({first,page});
            next+=page->rows.size();
            // Handles are never recycled. A stale ID fails explicitly.
            while (pages.size()>1 && (pages.size()>32 || next-pages.front().first>16384)) pages.pop_front();
            return {prefix,first};
        }
        const Frame *lookup(std::uint64_t &n) const {
            if (!n || n>=next) return nullptr;
            for (auto it=pages.rbegin();it!=pages.rend();++it) {
                if (n<it->first) continue;
                n-=it->first-1;
                return it->frame.get();
            }
            return nullptr;
        }
    };
    std::array<Pool,4> pools_{{{"@call:"},{"@ref:"},{"@sym:"},{"@hit:"}}};
    std::shared_ptr<const Frame> last_;
    std::optional<LinearListing> listing_;
    DecimalAddresses numbers_,offsets_;
    bool v2_,compact_;
    static constexpr std::size_t v1_batch_history_limit=4096;
    std::string ambiguity(std::string_view token) const {
        const bool offset=token.starts_with("off:");
        if (offset) token.remove_prefix(4);
        std::uint64_t n=0;
        if (token.size()<2 || token.front()=='0' || !parse_decimal(token,n)) return {};
        const bool current=listing_ ? !offset && listing_->contains(n) :
            last_ && (!offset || last_->offsets) &&
            std::any_of(last_->rows.begin(),last_->rows.end(),[&](const Address &row){return row.n==n;});
        const bool file=current ? last_ && last_->offsets : offsets_.contains(n);
        if (!current && !file && (offset || !numbers_.contains(n))) return {};
        return "ambiguous address: previous JSON "+std::string(file ? "off:dec:" : "dec:")+std::string(token)+
               " or hexadecimal "+(offset ? "off:0x" : "0x")+std::string(token);
    }
public:
    explicit SessionAddresses(bool v2,bool compact):v2_(v2),compact_(compact) {}
    struct Selection {
        std::optional<std::uint64_t> fragment;
        bool verified_reader=false;
    };
    void remember(LinearListing listing) {
        last_.reset();
        listing_=std::move(listing);
    }
    HandleRange remember(const NativeAnswer &answer,const NativeRequest &q,const Selection &selection) {
        const auto mode=q.mode;
        auto frame=std::make_shared<Frame>();
        frame->owner=answer.direct_call_owner;
        frame->ref=answer.direct_ref_target;
        frame->sites=mode==M::References || mode==M::Calls;
        frame->outline_rows=answer.outline_rows;
        frame->state_origin=answer.state_origin;
        frame->directory=answer.dispatch_directory;
        frame->fragment=selection.fragment && !frame->outline_rows && !answer.lines.empty() &&
                        answer.lines.front().rva==*selection.fragment;
        frame->offsets=mode==M::Search || mode==M::SearchNext;
        auto &rows=frame->rows;
        rows.reserve(answer.hits.size()+answer.lines.size());
        for (const auto &hit:answer.hits) {
            auto &row=rows.emplace_back(Address{hit.offset,hit_prefix(hit)});
            if (hit.captured && hit.rva) row.captured=*hit.rva;
        }
        for (const auto &line:answer.lines) {
            const bool selected=q.selected_reader && (q.selected_reader>>32)==line.rva;
            const auto entry=line.reader_entry==UINT32_MAX && selected ?
                static_cast<std::uint32_t>(q.selected_reader) : line.reader_entry;
            const auto word=(std::uint64_t(line.rva)<<32)|entry;
            const bool verified=entry!=UINT32_MAX &&
                ((selected && q.selected_reader==word && selection.verified_reader) ||
                 std::binary_search(answer.reader_entries.begin(),answer.reader_entries.end(),word));
            rows.push_back({line.rva,{},entry,line.state_value,verified});
        }
        for (const auto &function:answer.functions)
            for (const auto &line:function.lines) rows.push_back({line.rva,{}});
        // Long v1 batch scripts enumerate bare hexadecimal function addresses.
        // A numeric collision with an old ordinary body row must not reject a
        // later function. Explicitly addressed v1 pages and compact pages
        // protect copied JSON numbers across later results. V2 requires
        // explicit addresses regardless of earlier pages.
        const bool explicit_base=q.location.starts_with("0x") || q.location.starts_with("0X") ||
            q.location.starts_with("dec:") || q.location.starts_with("rva:") || q.location.starts_with("va:") ||
            q.location.starts_with("off:");
        if (!v2_ && (frame->offsets || site_rows(mode) ||
                     ((compact_ || explicit_base) && rows.size()<=v1_batch_history_limit))) {
            auto &history=frame->offsets ? offsets_ : numbers_;
            for (const auto &row:rows) history.insert(row.n);
            if (answer.selected_call) numbers_.insert(answer.selected_call->rva);
            if ((compact_ || explicit_base) && answer.next_rva) numbers_.insert(*answer.next_rva);
        }
        listing_.reset();
        last_=frame;
        if (mode==M::Calls) return pools_[0].issue(frame);
        if (mode==M::References) return pools_[1].issue(frame);
        if (uses_filter(mode) || mode==M::Switches || mode==M::FunctionSummary || frame->directory ||
            (frame->state_origin!=UINT32_MAX && q.location.ends_with("[*]")))
            return pools_[2].issue(frame);
        if (frame->offsets) return pools_[3].issue(frame);
        return {};
    }

    // Resolve into owned strings before queuing a job or saving a cursor.
    // Only the selected row carries reader and direct-call evidence.
    std::string resolve(NativeRequest &q,std::string &location,std::string &from,Selection &selection,
                        bool legacy_focus) const {
        if (q.mode==M::Search || q.mode==M::SearchNext || uses_filter(q.mode)) return {};
        std::string_view input=q.location,tail;
        const bool caller=q.selects_caller();
        const bool call=caller || ((q.mode==M::References || q.mode==M::Explain) && input.starts_with("call:"));
        if (call) {
            location=caller ? "caller:" : "call:";
            input.remove_prefix(location.size());
            if (caller) {
                const auto pos=input.find(',');
                if (pos!=input.npos) { tail=input.substr(pos); input=input.substr(0,pos); }
            }
        }
        if (has_sources(q.mode) && (input.starts_with("slice:back:") || input.starts_with("slice:forward:"))) {
            location=input.substr(0,input.find(':',6)+1);
            input.remove_prefix(location.size());
            const auto pos=input.rfind(',');
            if (pos!=input.npos) {tail=input.substr(pos);input=input.substr(0,pos);}
        } else if (has_sources(q.mode) && (input.starts_with("context:") || input.starts_with("layout:"))) {
            location=input.substr(0,input.find(':')+1);
            input.remove_prefix(location.size());
        }
        if (q.mode==M::Handlers && (input.starts_with("func:") || input.starts_with("pc:"))) {
            location=input.substr(0,input.find(':')+1);
            input.remove_prefix(location.size());
        }
        auto error=expand(input,q,location,selection,false,call,legacy_focus);
        if (!error.empty()) return error;
        location+=tail;
        q.location=location;
        if (!q.from.empty()) {
            error=expand(q.from,q,from,selection,true,false,false);
            if (!error.empty()) return error;
            q.from=from;
        } else if (selection.fragment) {
            q.from=q.location;
            if (q.skip) selection.fragment.reset();
        }
        if (selection.verified_reader) q.reader_entries={&q.selected_reader,1};
        return {};
    }
private:
    std::string expand(std::string_view input,NativeRequest &q,std::string &storage,Selection &selection,
                       bool from,bool call,bool legacy_focus) const {
        const auto mode=from ? M::Assembly : q.mode;
        if (v2_) {
            auto error=explicit_address(input,mode);
            if (!error.empty()) return error;
        }
        while (!input.empty()) {
            const auto end=separator(input);
            const auto token=input.substr(0,end);
            const bool body=has_sources(mode);
            const auto name=token.substr(0,body ? token.find('[') : token.npos);
            const auto typed=std::find_if(pools_.begin(),pools_.end(),[&](const Pool &p){return name.starts_with(p.prefix);});
            const bool named=typed!=pools_.end();
            if (named || (name.starts_with('@') && name.size()>1 && name[1]>='0' && name[1]<='9')) {
                std::uint64_t i=0;
                const auto number=name.substr(named ? typed->prefix.size() : 1);
                if (!parse_decimal(number,i) || !i) return "invalid row reference";
                Frame linear;
                const auto *frame=named ? typed->lookup(i) : last_.get();
                if (!named && listing_) {
                    if (const auto rva=listing_->select(i-1)) {
                        linear.rows.push_back({*rva,{}});
                        i=1;
                        frame=&linear;
                    }
                }
                if (!frame || i>frame->rows.size())
                    return named ? "unknown or expired result handle" : "row reference outside the previous result";
                const auto &address=frame->rows[i-1];
                const bool plain=!from && !call && storage.empty();
                const bool single=plain && end==input.npos && token==name && q.from.empty();
                if (body && single && frame->directory) {
                    storage=hex_address(address.n)+"[*]";
                    return {};
                }
                if (body && single && frame->state_origin!=UINT32_MAX) {
                    storage=hex_address(frame->state_origin)+"["+std::to_string(address.state)+"]";
                    return {};
                }
                if (body && single && (i<=frame->outline_rows ||
                    (!q.skip && mode==M::Explain && i==1 && frame->fragment))) selection.fragment=address.n;
                if (plain && address.entry!=UINT32_MAX) {
                    q.selected_reader=(address.n<<32)|address.entry;
                    selection.verified_reader=address.verified_reader;
                }
                if (body && single && !q.skip && (v2_ || named || legacy_focus)) {
                    if (mode==M::Explain) {
                        q.direct_call_owner=frame->owner;
                        q.direct_ref_target=frame->ref;
                    }
                    if (frame->sites && (v2_ || named) && address.n<UINT32_MAX)
                        q.selected_instruction=static_cast<std::uint32_t>(address.n);
                }
                const bool instruction=plain && search_instruction(mode);
                const bool string_site=mode==M::References || instruction;
                if (frame->offsets && mode!=M::References && address.captured!=UINT32_MAX) {
                    // The same captured bytes can back more than one VA.
                    // Keep the exact selected run for instruction lookup.
                    storage+="rva:"+hex_address(address.captured);
                    q.captured_hit=instruction;
                } else {
                    storage+=frame->offsets && !string_site ? "off:" : address.prefix;
                    storage+=hex_address(address.n);
                }
                storage+=token.substr(name.size());
            } else {
                if (!v2_ && (compact_ || (!from && end==input.npos))) {
                    auto error=ambiguity(compact_ ? token.substr(0,token.find('[')) : token);
                    if (!error.empty()) return error;
                }
                storage+=token;
            }
            if (end==input.npos) break;
            const auto length=input[end]==',' ? 1u : 2u;
            storage+=input.substr(end,length);
            input.remove_prefix(end+length);
        }
        return {};
    }
};

struct SessionPage {
    dfa::NativeMode mode;
    std::string address, from;
    std::uint32_t limit, skip;
    std::uint64_t selected_reader=0;
    bool function_batch=false,direct_calls=false,verified_reader=false;
    std::optional<SourceMap> source_override{};
    bool captured_hit=false;

    ListOptions listing{};
    static std::optional<SessionPage> after(const dfa::NativeRequest &q, const dfa::NativeAnswer &result,bool compact) {
        using M = dfa::NativeMode;
        // A script may drain a search until it reads an empty page. Keep
        // its EOF cursor until a different query replaces the result.
        if (q.mode == M::Search || q.mode == M::SearchNext)
            return SessionPage{M::SearchNext, {}, {}, q.limit, 0};
        if (!result.limited && std::none_of(result.functions.begin(), result.functions.end(),
                                             [](const auto &fn) { return fn.limited; })) return {};
        if (!result.next_address.empty())
            return SessionPage{q.mode, result.next_address, {}, q.limit, 0};
        if (result.next_rva) {
            char buf[8];
            const auto end = std::to_chars(buf, buf + sizeof(buf), *result.next_rva, 16).ptr;
            return SessionPage{q.mode, "0x" + std::string(buf, end), {}, q.limit, 0};
        }
        const auto count=result.rows_consumed(q.limit);
        const auto offset=result.selected_page_skip.value_or(q.skip);
        if (offset > UINT32_MAX - count) return {};
        if (result.selected_call) {
            // Continue at the selected instruction, without re-running the
            // reference query. Origin needs the same physical operand.
            auto site=hex_address(result.selected_call->rva);
            if (q.mode==M::Explain) site="call:"+site;
            if (q.mode==M::Origin) site.append(q.location.substr(q.location.rfind(',')));
            return SessionPage{q.mode,std::move(site),std::string(q.from),q.limit,offset+count};
        }
        if (compact && !result.functions.empty()) {
            // Carry the original spellings and order, including duplicate
            // requests. Exhausted functions have no rows to number with @N.
            std::string pending;
            for (const auto &item:result.functions) {
                if (!item.limited) continue;
                if (!pending.empty()) pending+=',';
                pending+=item.requested_address;
            }
            return SessionPage{q.mode,std::move(pending),{},q.limit,q.skip+count,0,true};
        }
        return SessionPage{q.mode,std::string(q.location),std::string(q.from),q.limit,offset+count,q.selected_reader,
                           false,q.direct_calls};
    }
};

} // namespace dfa::cli
