#include "native_elf_records.hpp"
#include "native_exception.hpp"
#include <limits>

namespace dfa::native {
struct ElfExceptions {
    std::vector<std::uint32_t> roots;
    bool complete=true;
};

namespace {
using namespace elf_detail;
struct BadLsda {};
void require(bool ok) { if (!ok) throw BadLsda{}; }

struct Cursor {
    Bytes data;
    U32 base;
    U32 pos=0;
    U32 position() const { return base+pos; }
    unsigned byte() {
        require(pos<data.size());
        return data[pos++];
    }
    static unsigned width(unsigned encoding) {
        switch (encoding&15) {
        case 0: case 4: case 12: return 8;
        case 2: case 10: return 2;
        case 3: case 11: return 4;
        default: return 0;
        }
    }
    // Every offset and action number used below must fit the 32-bit
    // image. Decode in 64 bits and reject before narrowing or adding.
    std::int64_t leb(bool sign=false) {
        std::int64_t result=0;
        for (unsigned shift=0;shift<=28;shift+=7) {
            const auto b=byte();
            result|=std::int64_t(b&127)<<shift;
            if (!(b&128)) {
                if (sign && (b&64)) result-=std::int64_t{1}<<(shift+7);
                require(result>=INT32_MIN && result<=UINT32_MAX);
                return result;
            }
        }
        throw BadLsda{};
    }
    U32 count(unsigned encoding=1) {
        require(encoding<=15);
        if (encoding==1) return static_cast<U32>(leb());
        if (encoding==9) {
            const auto n=leb(true);
            require(n>=0);
            return static_cast<U32>(n);
        }
        const auto n=integer(encoding);
        require(n<=UINT32_MAX);
        return static_cast<U32>(n);
    }
    U64 integer(unsigned encoding) {
        const auto n=width(encoding);
        require(n && data.size()>=pos && data.size()-pos>=n);
        U64 raw=0;
        std::memcpy(&raw,data.data()+pos,n);
        pos+=n;
        if ((encoding&8) && n<8 && (raw&(U64(1)<<(n*8-1)))) raw|=UINT64_MAX<<(n*8);
        return raw;
    }
    // A zero is a null entry even for a PC-relative encoding. Keep
    // indirect type references at the physical slot for naming.
    std::optional<U32> pointer(const Image &image,unsigned encoding) {
        const auto slot=position();
        const auto value=integer(encoding);
        if (!value) return {};
        switch (encoding&0x70) {
        case 0: {
            const auto rva=image.from_va(value);
            require(rva.has_value());
            return rva;
        }
        case 0x10: {
            const auto delta=std::bit_cast<std::int64_t>(value);
            if (delta< -std::int64_t(slot) || delta>=std::int64_t(image.pe.image_size)-slot)
                throw BadLsda{};
            return static_cast<U32>(slot+delta);
        }
        default: throw BadLsda{};
        }
    }
};

std::string_view indirect_name(const Image &image,U32 slot) {
    auto name=elf_relocation_name(image,slot);
    if (!name.empty()) return name;
    if (const auto p=elf_relative_pointer(image,slot)) return image.symbols->label(p->target);
    if (field<U16>(image.bytes,16)==2 && image.at(slot).size()>=8 && elf_unrelocated(image,slot,8))
        if (const auto local=image.from_va(field<U64>(image.at(slot),0))) return image.symbols->label(*local);
    return {};
}

std::string hint(std::string_view type) {
    if (!type.starts_with("_ZTI") || type.size()>128) return {};
    for (unsigned char c:type)
        if (c<33 || c>126) return {};
    return " ("+std::string(type)+")";
}

struct Lsda {
    const Image &image;
    const ElfEhFrame &fn;
    bool roots_only;
    unsigned &work;
    Bytes bytes;
    U32 actions=0,types_end=0,first_type=0,last_action=0,last_spec=0;
    unsigned types=255;
    bool catches=false;
    void step() {
        require(work!=0);
        --work;
    }
    std::optional<U32> type_info(U32 index) {
        const auto width=Cursor::width(types);
        require(index && width && last_action<=types_end && U64(index)*width<=types_end-last_action);
        const auto at=types_end-index*width;
        first_type=std::min(first_type,at);
        Cursor entry{bytes,fn.lsda,at};
        // The all-roots view and a single handlers query must agree on
        // the validity of the action, including its type references.
        return entry.pointer(image,types);
    }
    void actions_for(U32 action,std::string &detail) {
        if (!action) {
            if (!roots_only) detail="cleanup";
            return;
        }
        require(action<=types_end-actions);
        auto pos=actions+(action-1);
        std::array<U32,64> seen{};
        for (unsigned i=0;;++i) {
            step();
            require(i<seen.size() && pos>=actions && pos<first_type &&
                    std::find(seen.begin(),seen.begin()+i,pos)==seen.begin()+i);
            seen[i]=pos;
            Cursor a{bytes.first(first_type),fn.lsda,pos};
            const auto filter=a.leb(true);
            const auto link=a.pos;
            const auto next=a.leb(true);
            last_action=std::max(last_action,a.pos);
            if (!detail.empty()) detail+=", ";
            if (!filter) {
                if (!roots_only) detail+="cleanup";
            } else if (filter<0) {
                // A dynamic exception specification indexes a separate
                // list following the type table. It is not a catch-all.
                catches=true;
                const auto offset=U64(-filter-1);
                require(types_end<=bytes.size() && offset<bytes.size()-types_end);
                Cursor spec{bytes,fn.lsda,types_end+static_cast<U32>(offset)};
                while (const auto index=spec.count()) {
                    step();
                    (void)type_info(index);
                }
                last_spec=std::max(last_spec,spec.pos);
                if (!roots_only) detail+="exception specification";
            } else {
                catches=true;
                const auto target=type_info(static_cast<U32>(filter));
                if (!roots_only) {
                    if (!target) detail+="catch (...)";
                    else {
                        detail+="catch type#"+std::to_string(filter);
                        detail+=hint(types&128 ? indirect_name(image,*target) : image.symbols->label(*target));
                    }
                }
            }
            if (!next) break;
            const auto to=std::int64_t(link)+next;
            require(to>=actions && to<first_type);
            pos=static_cast<U32>(to);
        }
    }
    ExceptionPaths parse() {
        // Keep both the section boundary (if present) and the next
        // independently verified LSDA. Section-less images use PT_LOAD.
        const auto &symbols=*image.symbols;
        bytes=image.at(fn.lsda);
        std::size_t cap=std::min<std::size_t>(1u<<20,bytes.size());
        const auto &limits=symbols.lsda_limits;
        const auto next=std::upper_bound(limits.begin(),limits.end(),fn.lsda);
        if (next!=limits.end()) cap=std::min<std::size_t>(cap,*next-fn.lsda);
        require(cap>=4 && image.readonly_section(fn.lsda,cap));
        bytes=bytes.first(cap);
        Cursor in{bytes,fn.lsda};
        const auto encoding=in.byte();
        U32 landing=fn.begin;
        if (encoding!=0xff) {
            require(!(encoding&128));
            const auto base=in.pointer(image,encoding);
            require(base.has_value());
            landing=*base;
        }
        types=in.byte();
        if (types!=0xff) {
            const auto offset=in.count();
            require(offset<=bytes.size()-in.pos && Cursor::width(types) && (types&0x70)<=0x10);
            first_type=types_end=in.pos+offset;
        }
        const auto fields=in.byte();
        require(fields<=15 && (Cursor::width(fields) || fields==1 || fields==9));
        const auto length=in.count();
        require(length<=bytes.size()-in.pos);
        actions=last_action=in.pos+length;
        require(!types_end || actions<=types_end);
        in.data=bytes.first(actions);
        ExceptionPaths out;
        U32 previous=fn.begin;
        while (in.pos<actions) {
            step();
            const auto start=in.count(fields),size=in.count(fields),delta=in.count(fields),action=in.count();
            require(start<=fn.end-fn.begin && size<=fn.end-fn.begin-start);
            const auto lo=fn.begin+start,hi=lo+size;
            require(lo>=previous);
            previous=hi;
            if (!delta) {
                require(!action);
                continue;
            }
            require(size && U64(landing)+delta<fn.end && landing+delta>=fn.begin);
            const auto pad=landing+delta;
            require(!image.at(pad,true).empty() && (types_end || !action));
            std::string detail;
            actions_for(action,detail);
            if (!roots_only) detail+="; for +0x"+hex_rva(lo)+"..+0x"+hex_rva(hi);
            out.paths.push_back({pad,"landing pad",std::move(detail),lo,hi});
        }
        require(elf_unrelocated(image,fn.lsda,std::max(last_spec,types_end ? types_end : actions)));
        const auto name=fn.indirect ? indirect_name(image,fn.personality) : symbols.label(fn.personality);
        const bool named=name=="__gxx_personality_v0" || name=="__gcc_personality_v0" ||
                         name=="rust_eh_personality" || name=="__objc_personality_v0";
        // Without a recognizable personality and a complete decoding
        // there is no stable contract for a foreign table. A stripped
        // local symbol still allows the independently verified layout.
        out.gnu_roots=named || name.empty();
        out.cleanup_only=out.gnu_roots && !catches;
        out.format=named ? "ELF LSDA" : "ELF LSDA layout; personality unverified";
        return out;
    }
};
} // namespace

ExceptionPaths elf_exception_paths(const Image &image,std::uint32_t entry,std::uint32_t end) {
    if (const auto frame=elf_eh_frame(image,entry,end)) {
        unsigned work=65536;
        try {
            return Lsda{image,*frame,false,work}.parse();
        } catch (const BadLsda &) {
            return {work ? "unsupported or invalid ELF LSDA" : "partial: ELF LSDA budget"};
        }
    }
    return {"no ELF language handler"};
}

std::span<const std::uint32_t> elf_landing_roots(const Image &image) {
    if (!image.is_elf()) return {};
    auto &symbols=*image.symbols;
    symbols.load(image);
    std::call_once(symbols.exceptions_once,[&] {
        auto index=std::make_shared<ElfExceptions>();
        auto &roots=index->roots;
        unsigned work=1u<<22;
        if (symbols.large_frames) index->complete=false;
        for (const auto &frame:symbols.protected_frames) {
            if (!work || roots.size()>=1u<<20) {
                index->complete=false;
                break;
            }
            --work;
            const auto range=symbols.function(frame.begin);
            if (!range || range->first!=frame.begin || range->second!=frame.end) {
                index->complete=false;
                continue;
            }
            auto local=std::min(65536u,work);
            const auto available=local;
            try {
                const auto paths=Lsda{image,frame,true,local}.parse();
                if (paths.gnu_roots) {
                    for (const auto &p:paths.paths) roots.push_back(p.entry);
                } else index->complete=false;
            } catch (const BadLsda &) {
                index->complete=false;
            }
            work-=available-local;
        }
        std::sort(roots.begin(),roots.end());
        roots.erase(std::unique(roots.begin(),roots.end()),roots.end());
        symbols.exceptions=std::move(index);
    });
    return symbols.exceptions->roots;
}

bool elf_landings_complete(const Image &image) {
    if (!image.is_elf()) return false;
    (void)elf_landing_roots(image);
    return image.symbols->exceptions->complete;
}
} // namespace dfa::native
