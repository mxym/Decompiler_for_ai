#pragma once

#include "dfa/native_query.hpp"
#include "native_xref_indirect.hpp"
#include "native_xref_request.hpp"
#include <algorithm>
#include <list>

namespace dfa::native::xref {
// The reference index records the address formed by LEA. To claim a read,
// independently verify the following load, its scale, width and registers.
inline std::optional<std::uint32_t> adjacent_load(const Image &image, std::uint32_t ip,
                                                  std::uint32_t base, unsigned width) {
    const auto bytes=image.at(ip,true);
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand op[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    const auto &decoder=intel_decoder();
    if (!decoder.read(bytes,ins,op) || ins.mnemonic!=ZYDIS_MNEMONIC_LEA || ins.address_width!=64 ||
        op[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op[0].size!=64 ||
        op[1].type!=ZYDIS_OPERAND_TYPE_MEMORY || op[1].mem.base!=ZYDIS_REGISTER_RIP ||
        std::int64_t(ip)+ins.length+op[1].mem.disp.value!=base) return {};
    const auto reg=op[0].reg.value;
    const auto size=ins.length;
    if (!decoder.read(bytes.subspan(size),ins,op) || ins.address_width!=64 ||
        (ins.mnemonic!=ZYDIS_MNEMONIC_MOV && !(width==4 && ins.mnemonic==ZYDIS_MNEMONIC_MOVSXD)) ||
        op[1].type!=ZYDIS_OPERAND_TYPE_MEMORY || op[1].size!=8*width || op[1].mem.base!=reg ||
        op[1].mem.index==ZYDIS_REGISTER_NONE || op[1].mem.index==reg || op[1].mem.scale!=width ||
        op[1].mem.disp.value || op[1].mem.segment==ZYDIS_REGISTER_FS || op[1].mem.segment==ZYDIS_REGISTER_GS)
        return {};
    return ip+size;
}

// Initial data and possible RVA columns are kept separate from the immutable
// pointer proof used by control flow. A writable slot may change at runtime.
// A matching dword alone is especially weak evidence, so it additionally
// needs a reachable decoded read and is always described as a candidate.
class InitialTables {
    using U32=std::uint32_t;
    using U64=std::uint64_t;
    enum class Kind : std::uint8_t { WritableDir64, Rva32, ElfProtected, ElfWritable };
    struct Candidate {
        U32 slot,target;
        Kind kind;
        bool relocated;
        unsigned width() const { return kind==Kind::Rva32 ? 4 : 8; }
        const char *label() const {
            switch (kind) {
                case Kind::WritableDir64:return "initial writable DIR64";
                case Kind::Rva32:return "RVA32 candidate";
                case Kind::ElfProtected:return relocated ? "ELF protected RELATIVE" : "ELF read-only absolute";
                case Kind::ElfWritable:return relocated ? "ELF initial writable RELATIVE" : "ELF initial writable absolute";
            }
            return "";
        }
    };
    struct Row {
        Candidate item;
        U32 site=UINT32_MAX,base=UINT32_MAX;
        NativeLine line() const {
            const auto slot=hex_rva(item.slot);
            if (site==UINT32_MAX) {
                auto text=std::string(item.label())+(item.kind==Kind::Rva32 ? " for string +0x" : " pointer to string +0x");
                return {item.slot,text+hex_rva(item.target)};
            }
            auto text=base==UINT32_MAX ? "reads slot +0x"+slot :
                "table +0x"+hex_rva(base)+" reads slot +0x"+slot+" if index="+std::to_string((item.slot-base)/item.width());
            return {site,text+" ("+item.label()+")"};
        }
    };
    struct Result {
        U32 hit,owner;
        std::vector<Row> rows;
        bool partial=false,incomplete_code=false;
        std::size_t bytes() const { return sizeof(Result)+rows.capacity()*sizeof(Row); }
    };
    struct Budget {
        // These are query work bounds, independent of the result page size.
        // Exhaustion is explicit and cannot turn a prefix into a complete run.
        std::size_t fixups=16u<<20,probes=65536;
        static constexpr std::size_t rows=65536;
        bool exhausted=false;
        bool consume(std::size_t &left) {
            if (!left) {exhausted=true;return false;}
            --left;
            return true;
        }
    };
    std::list<Result> recent_;
    struct Block {
        U32 page,offset,size;
        bool writable;
    };
    std::vector<Block> blocks_;
    bool incomplete_=false,incomplete_pages_=false;
    // Compact rejection summaries. They contain no slot claims, so every
    // positive page must be checked against the original bytes again.
    struct Page { U32 rva,size; U64 raw,regions; };
    std::optional<std::vector<Page>> pages_;
    static U64 region(U32 target) { return UINT64_C(1)<<((target>>9)&63); }

    static bool direct_read(const Image &image,U32 ip,U32 slot,unsigned width) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand op[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!intel_decoder().read(image.at(ip,true),ins,op) || ins.address_width!=64 ||
            (ins.mnemonic!=ZYDIS_MNEMONIC_MOV && !(width==4 && ins.mnemonic==ZYDIS_MNEMONIC_MOVSXD))) return false;
        const auto &mem=op[1].mem;
        return op[1].type==ZYDIS_OPERAND_TYPE_MEMORY && op[1].size==width*8 && mem.base==ZYDIS_REGISTER_RIP &&
               mem.segment!=ZYDIS_REGISTER_GS && mem.segment!=ZYDIS_REGISTER_FS &&
               std::int64_t(ip)+ins.length+mem.disp.value==slot;
    }

    // The ordinary PE loader exclusions cover imports and guard pointers.
    // For the supplementary table search also check every overlapping base
    // relocation, including straddling and duplicate entries on other pages.
    bool fixups_match(const Image &image,U32 slot,unsigned width,bool expect_dir64,Budget &budget) const {
        if (incomplete_) return false;
        const auto start=(slot>7 ? slot-7 : 0)&~4095u;
        const auto end=U64(slot)+width;
        auto it=std::lower_bound(blocks_.begin(),blocks_.end(),start,
                                 [](const auto &block,U32 key){return block.page<key;});
        bool found=false;
        if (it==blocks_.end() || it->page>=end) return !expect_dir64;
        const auto dir=image.at(image.xref_dirs.relocations.rva);
        for (;it!=blocks_.end() && it->page<end;++it) {
            const auto block=dir.subspan(it->offset,it->size);
            for (std::size_t pos=8;pos<block.size();pos+=2) {
                if (!(pos&8191)) Request::check();
                if (!budget.consume(budget.fixups)) return false;
                const auto raw=load_word<std::uint16_t>(block.data()+pos);
                const auto type=raw>>12;
                if (!type) continue;
                if (type==4) pos+=2; // HIGHADJ consumes a second record.
                const auto rva=U64(it->page)+(raw&4095);
                const auto bytes=type==3 ? 4 : type==1 || type==2 || type==4 ? 2 : 8;
                if (rva>=end || rva+bytes<=slot) continue;
                if (!expect_dir64 || found || type!=10 || rva!=slot) return false;
                found=true;
            }
        }
        return found==expect_dir64;
    }

    template<unsigned width>
    static U64 word(const std::uint8_t *bytes,U64 origin) {
        if constexpr (width==8) return load_word<U64>(bytes)-origin;
        else return load_word<U32>(bytes);
    }

    template<unsigned width>
    void scan_raw(const Image &image,U32 hit,U32 owner,const auto &observe) {
        const auto origin=width==8 ? image.pe.image_base : 0;
        const auto mask=region(hit)|region(owner);
        auto inspect=[&](U32 base,std::span<const std::uint8_t> bytes,bool summarize) {
            U64 regions=0;
            for (std::size_t offset=0;offset+width<=bytes.size();offset+=width) {
                const auto raw=word<width>(bytes.data()+offset,origin);
                if (raw>=image.pe.image_size || !raw) continue;
                const auto target=static_cast<U32>(raw);
                if (summarize) regions|=region(target);
                if (target==hit || target==owner) observe(base+static_cast<U32>(offset),target);
            }
            return regions;
        };
        if (!pages_) {
            std::vector<Page> next;
            U64 total=0;
            for (const auto &s:image.pe.sections) {
                const auto flags=s.characteristics&0xe0000000u;
                if (flags!=0x40000000u && !(width==8 && flags==0xc0000000u)) continue;
                const auto size=s.file_bytes(image.bytes.size());
                const auto aligned=(U64(s.rva)+width-1)&~U64(width-1);
                const auto end=std::min<U64>(image.pe.image_size,U64(s.rva)+size);
                if (end<=aligned) continue;
                // Overlapping PE sections cannot justify an unbounded second
                // walk of the same virtual pages in a malformed image.
                total+=end-aligned;
                if (total>image.pe.image_size) {incomplete_pages_=true;break;}
                for (auto at=aligned;at<end;at+=4096) {
                    Request::check();
                    const auto n=static_cast<U32>(std::min<U64>(4096,end-at));
                    const auto raw=s.raw_offset+(at-s.rva);
                    const auto bytes=image.bytes.subspan(static_cast<std::size_t>(raw),n);
                    const auto rva=static_cast<U32>(at);
                    if (const auto bits=inspect(rva,bytes,true)) next.push_back({rva,n,raw,bits});
                }
            }
            pages_.emplace(std::move(next));
        } else for (const auto &page:*pages_) {
            if (!(mask&page.regions)) continue;
            Request::check();
            inspect(page.rva,image.bytes.subspan(static_cast<std::size_t>(page.raw),page.size),false);
        }
    }

    std::vector<Candidate> candidates(const Image &image,U32 hit,U32 owner,FilePointers &slots,
                                      Budget &budget,bool &partial) {
        std::vector<Candidate> out;
        auto save=[&](Candidate item) {
            if (out.size()>=Budget::rows) partial=true;
            else out.push_back(item);
        };
        if (image.is_elf()) {
            partial|=!elf_loader_complete(image);
            for (const auto &p:elf_relative_pointers(image)) {
                Request::check();
                if (p.target==hit || p.target==owner)
                    save({p.slot,p.target,p.relro ? Kind::ElfProtected : Kind::ElfWritable,true});
            }
            // A raw ET_DYN addend is not an absolute address.
            if (image.bytes.size()>=18 && load_word<std::uint16_t>(image.bytes.data()+16)==2) {
                scan_raw<8>(image,hit,owner,[&](U32 slot,U32 target) {
                    if (!elf_unrelocated(image,slot,8)) return;
                    const auto p=elf_loaded_pointer(image,slot);
                    if (p && p->target==target)
                        save({slot,target,p->relro ? Kind::ElfProtected : Kind::ElfWritable,false});
                });
            }
        } else {
            if (!blocks_.empty()) {
                const auto dir=image.at(image.xref_dirs.relocations.rva);
                for (const auto &b:blocks_) {
                    Request::check();
                    if (!b.writable) continue;
                    const auto block=dir.subspan(b.offset,b.size);
                    const auto data=image.at(b.page);
                    for (std::size_t pos=8;pos<block.size();pos+=2) {
                        if (!(pos&8191)) Request::check();
                        const auto raw=load_word<std::uint16_t>(block.data()+pos);
                        if (raw>>12==4) pos+=2;
                        if (raw>>12!=10) continue;
                        const auto offset=raw&4095u;
                        const auto slot=b.page+offset;
                        const auto bytes=offset+8<=data.size() ? data.subspan(offset) : image.at(slot);
                        if (bytes.size()<8) continue;
                        const auto target=image.from_va(load_word<U64>(bytes.data()));
                        if (!target || (*target!=hit && *target!=owner) || slots.initial(slot,false)!=target ||
                            !fixups_match(image,slot,8,true,budget)) continue;
                        save({slot,*target,Kind::WritableDir64,true});
                    }
                }
            }
            scan_raw<4>(image,hit,owner,[&](U32 slot,U32 target) {
                if (slots.fixed_word(slot,4) && fixups_match(image,slot,4,false,budget))
                    save({slot,target,Kind::Rva32,false});
            });
        }
        std::sort(out.begin(),out.end(),[=](const auto &a,const auto &b) {
            if (a.target!=b.target) return a.target==hit;
            return a.slot<b.slot;
        });
        out.erase(std::unique(out.begin(),out.end(),[](const auto &a,const auto &b) {return a.slot==b.slot;}),out.end());
        return out;
    }

    bool same_table(const Image &image,const Candidate &item,U32 base,FilePointers &slots,Budget &budget) const {
        const auto extent=item.slot-base+item.width();
        if (item.kind==Kind::Rva32) {
            if (!image.readonly_section(base,extent) || !slots.fixed_word(base,4) ||
                !fixups_match(image,base,4,false,budget)) return false;
            const auto target=load_word<U32>(image.at(base).data());
            return target && image.readonly_section(target,1) && !image.at(target).empty();
        }
        if (item.kind==Kind::WritableDir64)
            return slots.initial(base,false) && fixups_match(image,base,8,true,budget);
        const auto p=elf_loaded_pointer(image,base);
        return p && p->relro==(item.kind==Kind::ElfProtected) && !image.at(p->target).empty();
    }

    Result collect(const Image &image,U32 hit,U32 owner,const auto &find) {
        Result result{hit,owner,{}};
        FilePointers slots(image,false);
        Budget budget;
        for (auto item:candidates(image,hit,owner,slots,budget,result.partial)) {
            if (result.rows.size()>=Budget::rows || budget.exhausted) {result.partial=true;break;}
            const auto first=result.rows.size();
            result.rows.push_back({item});
            // Walk backward only across consecutive validated words, always
            // requiring a real decoded read at the proposed array base.
            for (U32 n=0;n<128 && n<=item.slot/item.width() && !budget.exhausted;++n) {
                const auto base=item.slot-n*item.width();
                if (n && !same_table(image,item,base,slots,budget)) break;
                constexpr U32 batch=64;
                for (U32 skip=0;;skip+=batch) {
                    if (!budget.consume(budget.probes)) break;
                    Request::check();
                    auto refs=find(base,batch,skip);
                    result.incomplete_code|=refs.partial_xref;
                    for (const auto &ref:refs.lines) {
                        if (result.rows.size()>=Budget::rows) {budget.exhausted=true;break;}
                        if (ref.text=="address") {
                            if (const auto load=adjacent_load(image,ref.rva,base,item.width()))
                                result.rows.push_back({item,*load,base});
                        } else if (!n && ref.text=="memory" && direct_read(image,ref.rva,base,item.width()))
                            result.rows.push_back({item,ref.rva});
                    }
                    if (!refs.limited || budget.exhausted || skip>UINT32_MAX-batch) break;
                }
            }
            // A raw integer may be unrelated metadata. Relocations establish an
            // initial pointer on their own. Raw words also need read evidence.
            if (!item.relocated && result.rows.size()==first+1) result.rows.pop_back();
        }
        result.partial|=incomplete_ || incomplete_pages_ || budget.exhausted;
        return result;
    }

public:
    void block(U32 page,U32 offset,U32 size,bool writable) {
        if (blocks_.size()>=1u<<20) {incomplete_=true;return;}
        blocks_.push_back({page,offset,size,writable});
    }
    void finish(bool partial) {
        incomplete_|=partial;
        if (!std::is_sorted(blocks_.begin(),blocks_.end(),[](auto a,auto b) {return a.page<b.page;}))
            std::sort(blocks_.begin(),blocks_.end(),[](auto a,auto b) {return a.page<b.page;});
    }
    void append(const Image &image,U32 hit,U32 owner,U32 limit,U32 skip,NativeAnswer &answer,const auto &find) {
        if (image.dump || (image.symbols && !image.is_elf())) return;
        const auto it=std::find_if(recent_.begin(),recent_.end(),[&](const auto &r){return hit==r.hit && owner==r.owner;});
        if (it!=recent_.end()) recent_.splice(recent_.begin(),recent_,it);
        else {
            recent_.push_front(collect(image,hit,owner,find));
            std::size_t bytes=0;
            for (const auto &r:recent_) bytes+=r.bytes();
            while (recent_.size()>1 && (recent_.size()>32 || bytes>(8u<<20))) {
                bytes-=recent_.back().bytes();
                recent_.pop_back();
            }
        }
        const auto &result=recent_.front();
        if (result.partial || (result.incomplete_code && !answer.partial_xref)) {
            answer.partial_xref=true;
            answer.scope+="; partial initial-table search";
        }
        if (skip>=result.rows.size()) return;
        answer.scope+="; initial data, indexed reads conditional";
        for (std::size_t n=skip;n<result.rows.size();++n) {
            if (answer.lines.size()==limit) {answer.limited=true;break;}
            answer.lines.push_back(result.rows[n].line());
        }
    }
};
} // namespace dfa::native::xref
