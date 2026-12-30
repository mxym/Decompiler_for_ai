#include "native_xref_index.hpp"
#include "native_xref_replay.hpp"
#include "native_xref_archive.hpp"
#include "native_xref_ahead.hpp"
#include "native_cache.hpp"
#include "native_image.hpp"
#include "native_switch.hpp"
#include "native_xref_step.hpp"
#include "native_xref_sources.hpp"
#include "native_xref_flow.hpp"
#include "dfa/mapped_file.hpp"
#include <algorithm>
#include <array>
#include <chrono>
#include <cstring>
#include <fstream>
#include <future>
#include <initializer_list>
#include <random>

bool check_switch_prefix() {
    using namespace dfa::native;
    using namespace dfa::native::xref;
    // A plan records one negative check between the two discoveries.
    // A lookalike owner can reach the same second jump with the same
    // table count but a different set of known destinations.
    const std::array<std::uint32_t,4> first{0x3410,0x3413,0x3417,0x341a};
    const std::array<std::uint32_t,3> second{0x3210,0x3215,0x3218};
    const std::array<std::uint32_t,3> miss{0x3310,0x3314,0x3318};
    SwitchPlan plan;
    plan.id=57;
    plan.paths.emplace_back().record(first,0);
    plan.paths.emplace_back().record(miss,1);
    plan.paths.emplace_back().record(second,1);
    plan.tables[first.back()].targets={0x3511,0x3520};
    plan.tables[second.back()].targets={0x3611,0x3620};
    plan.seal();
    auto other=first;
    ++other[1];
    std::optional<SwitchTable> value;
    std::uint64_t ticket=0;
    if (plan.take(0,0,other,value,ticket) || plan.take(0,0,second,value,ticket) ||
        plan.take(0,0,std::span(first).last(3),value,ticket)) return false;
    if (!plan.take(0,0,first,value,ticket) || ticket!=57 || !value || value->targets.front()!=0x3511)
        return false;
    const auto active=ticket;
    if (plan.take(0,0,first,value,ticket) || plan.take(0,1,second,value,ticket) ||
        plan.take(58,1,second,value,ticket) || plan.take(active,2,second,value,ticket)) return false;
    if (!plan.take(active,1,miss,value,ticket) || value || ticket || plan.take(active,1,miss,value,ticket))
        return false;
    if (!plan.take(active,1,second,value,ticket) || ticket!=57 || !value || value->targets.front()!=0x3611)
        return false;
    return !plan.take(active,1,second,value,ticket);
}

bool check_local_transfers() {
    using namespace dfa::native;
    // Check a freshly assigned callback and direction-specific guards
    // in one immutable graph, including a separate dependency page.
    std::vector<std::uint8_t> bytes(0x12000),previous(bytes.size());
    auto add=[&](unsigned at,std::initializer_list<std::uint8_t> data) {
        std::copy(data.begin(),data.end(),bytes.begin()+at);
        const auto size=static_cast<unsigned>(data.size());
        previous[at+size]=static_cast<std::uint8_t>(size);
        return at+size;
    };
    auto address=[&](unsigned at,std::uint8_t reg,unsigned target) {
        const auto end=add(at,{0x48,0x8d,reg,0,0,0,0});
        const auto disp=target-end;
        std::memcpy(bytes.data()+at+3,&disp,4);
        return end;
    };
    auto ip=address(0x1000,0x1d,0x11000); // rbx = &slot
    for (unsigned i=0;i<192;++i) ip=add(ip,{0x8b,0x0e}); // mov ecx,[rsi]
    ip=address(ip,0x05,0x1800); // rax = &handler
    const auto site=add(ip,{0x48,0x89,0x03}); // mov [rbx],rax
    add(site,{0xff,0x13});
    add(0xfff8,{0x31,0xc9}); // xor ecx,ecx
    add(0xfffa,{0x0f,0x85,7,0,0,0}); // jne 10007
    const auto join=address(0x10000,0x1d,0x1900);
    add(join,{0xff,0xd3});
    const auto set=address(0x10400,0x1d,0x1800);
    const auto branch=add(set,{0x31,0xc9});
    const auto next=add(branch,{0x74,0x00}); // Taken edge and fall-through share an address.
    add(next,{0xff,0xd3});
    bytes[0x1800]=bytes[0x1900]=0xc3;
    Image image(bytes);
    image.pe.image_size=0x12000;
    image.pe.image_base=0x400000;
    image.pe.sections.push_back({".text",0x1000,0x10000,0x1000,0x10000,0x60000020});
    image.pe.sections.push_back({".data",0x11000,0x1000,0x11000,0x1000,0xc0000040});
    xref::FilePointers slots(image);
    xref::TransferDecode decoded;
    bool extra_root=false;
    xref::TransferPaths paths{
        [&](std::uint32_t at) {return at<previous.size() ? unsigned(previous[at]) : 0u;},
        [&](std::uint32_t at) {return at==0x1000 || (extra_root && at==site);},
        [&](std::uint32_t at,const auto &visit) {
            if (at==join) visit(0xfffa);
            if (at==next) visit(branch);
            return true;
        }
    };
    paths.decoded=&decoded;
    auto resolve=[&](unsigned at,xref::PointerSource src) {
        decoded.next_site();
        return paths.resolve(image,slots,at,src);
    };
    // A store can leave RBX unchanged but define [RBX]. The same LEA
    // can leave RBX unchanged while defining RAX.
    for (unsigned n=0;n<3;++n)
        if (!resolve(site,{3}).values.empty()) return false;
    xref::PointerSource memory;
    memory.table=true;
    for (auto source:{memory,xref::PointerSource{0}}) {
        const auto result=resolve(site,source);
        if (!result.complete || result.values!=std::vector<std::uint32_t>{0x1800}) return false;
    }
    for (unsigned n=0;n<2;++n) {
        const auto result=resolve(join,{3});
        if (!result.complete || result.values!=std::vector<std::uint32_t>{0x1900} ||
            result.first_page!=0 || result.last_page!=1) return false;
        const auto taken=resolve(next,{3});
        if (!taken.complete || taken.values!=std::vector<std::uint32_t>{0x1800}) return false;
    }
    // A newly discovered local call entry invalidates earlier proofs.
    decoded={};
    extra_root=true;
    return !resolve(site,{0}).complete;
}

bool check_switch_walks() {
    using namespace dfa::native;
    // Alternate two owners with the same relative layout. The last load
    // lies past the decode cache capacity, so it must still be visited.
    std::vector<std::uint8_t> bytes(0x20000,0x90);
    const auto put=[&](unsigned at,std::uint32_t n){std::memcpy(bytes.data()+at,&n,4);};
    const auto code=[&](unsigned at,std::initializer_list<std::uint8_t> data) {
        std::copy(data.begin(),data.end(),bytes.begin()+at);
    };
    for (unsigned n=0;n<3;++n) {
        const auto start=0x1000+n*0x9000,load=start+(n==2 ? 32 : 0x8100);
        const auto row=0x1f000+12*n;
        put(row,start); put(row+4,load+0x20); put(row+8,0x1f100);
        code(start,{0x48,0x8d,0x0d,0x59,0,0,0}); // rcx = start+0x60
        code(start+7,{0x83,0xe0,static_cast<std::uint8_t>(n ? 7 : 3)});
        if (n==2) code(start+10,{0x41,0xf7,0xe1}); // mul r9d implicitly replaces eax
        code(load,{0x48,0x63,0x14,0x81,0x48,0x01,0xca,0xff,0xe2,0xc3});
    }
    // The first, unresolved jump may reach either mask. A prediction
    // knows its own prefix, but cannot assign it a foreground revision.
    constexpr unsigned at=0x1c000;
    put(0x1f024,at); put(0x1f028,at+27); put(0x1f02c,0x1f100);
    code(at,{0x48,0x8d,0x0d,0x59,0,0,0,0xff,0xe2,0x83,0xe0,3,0xeb,3,0x83,0xe0,7,
             0x48,0x63,0x14,0x81,0x48,0x01,0xca,0xff,0xe2,0xc3});
    put(0x1f100,1);
    Image image(bytes);
    image.pe.image_size=0x20000;
    image.pe.sections.push_back({".text",0x1000,0x1f000,0x1000,0x1f000,0x60000020});
    image.pe.exception={true,0x1f000,48};
    SwitchFacts facts;
    for (unsigned n:{0,1,2,0,2}) {
        const auto start=0x1000+n*0x9000,load=start+(n==2 ? 32 : 0x8100);
        const std::array targets{load+9,load+9};
        for (unsigned i=0;i<3;++i) {
            facts.clear_walk();
            auto bound=[&](SwitchFacts *workspace) {
                const auto rows=std::span(targets).first(i);
                return switch_bound(image,start,load+0x20,load,load+7,0,1,rows,nullptr,false,-1,workspace);
            };
            const auto plain=bound(nullptr),cached=bound(&facts);
            if (bool(plain)!=(n!=2) || bool(cached)!=bool(plain)) return false;
            if (plain && (cached->base!=start+0x60 || cached->maximum!=(n ? 7 : 3) ||
                          cached->base!=plain->base || cached->maximum!=plain->maximum ||
                          cached->partial!=plain->partial || cached->dense!=plain->dense ||
                          cached->taken_entry!=plain->taken_entry)) return false;
        }
    }
    SwitchFacts ahead;
    ahead.memo=facts.memo;
    std::map<std::uint32_t,SwitchTable> known;
    auto prove=[&](SwitchFacts &s,unsigned version,unsigned mask,const SwitchInput *limit=nullptr) {
        s.clear_walk();
        s.version=version;
        s.input=limit;
        known[at+7].targets={at+(mask==3 ? 9u : 14u)};
        const auto b=switch_bound(image,at,at+27,at+17,at+24,0,1,{},mask ? &known : nullptr,false,-1,&s);
        s.input=nullptr;
        if (!mask) return !b;
        return b && b->base==at+0x60 && b->maximum==mask && b->dense &&
               !b->guarded_nonzero && !b->sparse;
    };
    for (unsigned mask:{3,7,3,7}) {
        const auto revision=mask==3 ? 1u : 2u;
        if (!prove(facts,revision,mask) || !prove(ahead,0,mask==3 ? 7 : 3) || !prove(ahead,0,0) ||
            !prove(facts,revision,mask)) return false;
        // Six common instructions and one arm, plus the optional jump.
        const unsigned charge=mask==3 ? 8 : 7;
        unsigned work=charge;
        const SwitchInput input{UINT32_MAX,UINT32_MAX,work};
        if (!prove(facts,revision,mask,&input) || work) return false;
        work=charge-1;
        if (prove(ahead,0,mask,&input) || work) return false;
        work=charge;
        if (!prove(ahead,0,mask,&input) || work) return false;
    }
    return true;
}

bool check_transfer_cache() {
    if (!check_switch_walks()) return false;
    using namespace dfa::native;
    using Decode=xref::TransferDecode;
    for (unsigned n=0;n<=ZYDIS_REGISTER_MAX_VALUE;++n) {
        const auto reg=static_cast<ZydisRegister>(n);
        const auto full=ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,reg);
        const int number=ZydisRegisterGetClass(full)==ZYDIS_REGCLASS_GPR64 ? ZydisRegisterGetId(full) : -1;
        if (enclosing64(reg)!=full || gpr_number(reg)!=number) return false;
    }
    Decode cache;
    Decode::Data scratch;
    // Alternate colliding tags, exhaust the storage, then revisit an
    // old entry. Preserve implicit operands as well as immediates.
    const std::array<std::uint8_t,1> push{0x53};
    const std::array<std::uint8_t,1> incomplete{0x0f};
    const Decode::Data *held=nullptr;
    for (unsigned i=0;i<9216;++i) {
        const auto at=(i%2 ? 0x4000 : 0)+(i/2);
        const std::array<std::uint8_t,5> mov{0xb8,static_cast<std::uint8_t>(i),
                                            static_cast<std::uint8_t>(i>>8),0,0};
        for (unsigned pass=0;pass<2;++pass) {
            const auto *v=cache.read(at,mov,scratch);
            if (!v || v->ins.mnemonic!=ZYDIS_MNEMONIC_MOV || v->ops[1].imm.value.u!=i) return false;
            if (v!=&scratch) v->written={0,1,2,true,true};
        }
        if (i==128) {
            held=cache.read(0x8000,push,scratch);
            if (!held || held==&scratch || held->ins.operand_count<=held->ins.operand_count_visible) return false;
        }
        if (!(i%32) && cache.read(0x16000+i,incomplete,scratch)) return false;
    }
    if (!held || held->ins.mnemonic!=ZYDIS_MNEMONIC_PUSH || held->ops[0].reg.value!=ZYDIS_REGISTER_RBX)
        return false;
    // Only the next independent site may reuse this storage. Neither
    // a failed read nor a new instruction may inherit old flag facts.
    if (cache.read(0x24000,push,scratch)!=&scratch) return false;
    cache.next_site();
    if (cache.read(0x24000,incomplete,scratch)) return false;
    const auto *fresh=cache.read(0x24000,push,scratch);
    if (!fresh || fresh==&scratch || fresh->written.ready || fresh->ip!=0x24000 ||
        fresh->ins.mnemonic!=ZYDIS_MNEMONIC_PUSH || !check_local_transfers()) return false;

    // Compare every cached entry decision with a full lookup. Include
    // disordered rows, gaps, repeated starts and a chained unwind record.
    std::vector<std::uint8_t> bytes(0x4000);
    Image image(bytes);
    image.pe.image_size=0x4000;
    image.pe.sections.push_back({".text",0x1000,0x3000,0x1000,0x3000,0x60000020});
    image.pe.exception={true,0x3000,12*24};
    auto put=[&](unsigned addr,std::uint32_t x){std::memcpy(bytes.data()+addr,&x,4);};
    std::mt19937 rng(329);
    for (unsigned sample=0;sample<24;++sample) {
        for (unsigned j=0;j<24;++j) {
            const auto row=0x3000+12*j;
            const auto start=0x1000+32*(sample && j>2 ? rng()%24 : j);
            put(row,start);
            put(row+4,start+(j==0 ? 32 : 24));
            put(row+8,j==1 ? 0x3300 : 0x3320);
        }
        put(0x3300,1+4*8);
        std::memcpy(bytes.data()+0x3304,bytes.data()+0x3000,12);
        put(0x3320,1);
        std::pair<std::uint32_t,std::uint32_t> interval{};
        for (unsigned i=0;i<3*0x300;++i) {
            const auto ip=0x1000+(i<0x300 ? i : i<0x600 ? 0x5ff-i : rng()%0x300);
            const auto piece=image.runtime_piece(ip);
            if (image.runtime_start(ip,interval)!=bool(piece && piece->begin==ip)) return false;
        }
    }
    return true;
}

bool check_xref_source_sets() {
    using namespace dfa::native::xref;
    constexpr std::uint32_t base = 0x1000, region = 0x20000;
    for (unsigned n : {32u, 193u, 256u}) {
        std::vector<std::uint8_t> code(256 * 32 + 32, 0x90);
        Bucket expected;
        for (unsigned i = 0; i < n; ++i) {
            const auto offset = n == 32 ? 0 : 32 * ((73 * i) % 256) + (i % 59 == 0);
            const auto ip = base + offset;
            const auto target = region + 49 + (n == 32 ? 0 : n == 193 ? i / 3 : 7 * i);
            auto *p = code.data() + offset;
            auto kind = Address;
            unsigned len = 7;
            if (n != 32 && i % 4 == 0) {
                *p = 0xe8;
                len = 5;
                kind = Call;
            } else {
                p[0] = 0x48;
                p[1] = n != 32 && i % 2 ? 0x8b : 0x8d;
                p[2] = 5;
                if (p[1] == 0x8b) kind = Memory;
            }
            const auto disp = target - ip - len;
            std::memcpy(p + len - 4, &disp, 4);
            expected.push_back((std::uint64_t(target & bucket_mask) << 35) | (std::uint64_t(ip) << 3) | kind);
        }
        std::sort(expected.begin(), expected.end());
        dfa::native::Image image(code);
        image.pe.image_size = 0x30000;
        const auto size = static_cast<std::uint32_t>(code.size());
        image.pe.sections.push_back({".text", base, size, 0, size, 0x20000000});
        std::array<std::uint8_t, 2048> buffer{};
        std::uint32_t format = 0;
        const auto bytes = pack_source_set(expected, buffer, format);
        if (!bytes) return false;
        auto frame = std::span(buffer).first(bytes);
        const auto first = region + static_cast<std::uint32_t>(expected.front() >> 35);
        const auto last = region + static_cast<std::uint32_t>(expected.back() >> 35);
        std::array<std::uint64_t, 256> actual{};
        auto read = [&] { return unpack_source_set(image, first, last, format, frame, actual); };
        if (read() != n || !std::equal(expected.begin(), expected.end(), actual.begin())) return false;
        if (unpack_source_set(image, first, last, format, frame.first(bytes - 1), actual) ||
            unpack_source_set(image, first, last, format | (1u << 30), frame, actual)) return false;
        frame[8] ^= 1;
        if (read()) return false;
        frame[8] ^= 1;
        if (n == 256) {
            // A shared frame keeps its own source base and its own checksum.
            // Move both code and targets to exercise a hit in the second row.
            constexpr unsigned delta = 0x4000;
            std::vector<std::uint8_t> both(delta + code.size(), 0x90);
            std::copy(code.begin(), code.end(), both.begin());
            std::copy(code.begin(), code.end(), both.begin() + delta);
            dfa::native::Image full(both);
            full.pe.image_size = image.pe.image_size;
            const auto length = static_cast<std::uint32_t>(both.size());
            full.pe.sections.push_back({".text", base, length, 0, length, 0x20000000});
            auto shifted = expected;
            for (auto &key : shifted) key += (std::uint64_t(delta) << 35) + (delta << 3);
            std::array<std::uint8_t, 2048> other{};
            std::uint32_t second = 0;
            if (pack_source_set(shifted, other, second) != bytes || format != second) return false;
            constexpr unsigned directory = 60 + 2 * 16, shared = 1u << 24;
            std::vector<std::uint8_t> disk(directory + bytes + 12);
            auto put = [&](std::size_t off, std::uint32_t value) { std::memcpy(disk.data() + off, &value, 4); };
            std::memcpy(disk.data(), "ARXREF09", 8);
            put(20, 2*n); put(32, 2);
            put(60, first); put(64, last); put(72, format);
            put(76, first+delta); put(80, last+delta); put(84, static_cast<std::uint32_t>(bytes)); put(88, format | shared);
            std::memcpy(disk.data() + directory, frame.data(), bytes);
            const auto alias = directory + bytes;
            put(alias, 1);
            std::memcpy(disk.data() + alias + 4, other.data(), 4);
            std::memcpy(disk.data() + alias + 8, other.data() + 8, 4);
            // An unsealed file is a miss. Exercise frame validation
            // independently using the synthetic body below.
            if (EncodedIndex::from_disk(disk, first + delta, 1, 0, false, &full)) return false;
            auto hit = [&] {
                return EncodedIndex::from_verified_disk(disk, first + delta, 1, 0, false, &full, Detail::Full);
            };
            auto answer = hit();
            if (!answer || answer->limited || answer->lines.size() != 1 || answer->lines[0].text != "call" ||
                answer->lines[0].rva != static_cast<std::uint32_t>(shifted.front() >> 3)) return false;
            put(alias, 2);
            if (hit()) return false;
            put(alias, 0);
            if (hit()) return false;
            put(alias, 1);
            put(72, format | shared);
            if (hit()) return false;
            put(72, format);
            disk[alias+8] ^= 1;
            if (hit()) return false;
        }
        const auto ip = static_cast<std::uint32_t>(expected.front() >> 3);
        auto &opcode = code[ip - base + (code[ip - base] == 0x48)];
        opcode = opcode == 0xe8 ? 0xe9 : opcode == 0x8d ? 0x8b : 0x8d;
        if (read()) return false; // Same source and target, different kind.
    }
    return true;
}

bool check_xref_archives() {
    using namespace dfa::native;
    using namespace dfa::native::xref;
    namespace fs=std::filesystem;
    const auto root=fs::temp_directory_path()/
        ("dfa-xref-archives-"+std::to_string(std::chrono::steady_clock::now().time_since_epoch().count()));
    if (!fs::create_directory(root)) return false;
    struct Cleanup {
        fs::path root;
        ~Cleanup() { std::error_code ec; fs::remove_all(root,ec); }
    } cleanup{root};
    const auto directory=root/(std::string(64,'a')+".qix");
    std::vector<Bucket> buckets(16);
    for (unsigned id=0;id<16;++id)
        buckets[id].push_back((std::uint64_t(0x100+id)<<35)|(std::uint64_t(0x1200+id)<<3)|Address);
    EncodedIndex index;
    index.stats.edges=16;
    if (!index.flush(buckets,16,true) || !index.save_directory(directory)) return false;
    std::array<CacheWrite,16> records;
    for (unsigned id=0;id<16;++id)
        if (!index.cache_region({},id,directory,&records[id]) || !records[id].write) return false;

    std::promise<void> ready;
    const auto release=ready.get_future().share();
    std::array<std::future<bool>,8> writers;
    for (unsigned i=0;i<8;++i)
        writers[i]=std::async(std::launch::async,[&,i] {
            std::array<RegionArchives::Member,2> pair{{{i,&records[i]},{i+8,&records[i+8]}}};
            release.wait();
            RegionArchives::save(directory,pair);
            return records[i].saved && records[i+8].saved;
        });
    ready.set_value();
    for (auto &writer:writers) if (!writer.get()) return false;
    auto verify=[&](unsigned except=UINT32_MAX) {
        RegionArchives reader;
        for (unsigned id=0;id<16;++id) {
            const auto member=reader.read(directory,id);
            const auto view=EncodedIndex::checked_region(member,id);
            if (id==except) {
                if (!view.empty()) return false;
                continue;
            }
            const auto reply=EncodedIndex::from_disk(view,(id<<16)+0x100+id,1,0,true);
            if (!reply || reply->lines.size()!=1 || reply->lines[0].rva!=0x1200+id) return false;
        }
        return reader.read(directory,42).empty();
    };
    if (!verify() || RegionArchives::contains(directory,50)) return false;
    const auto file=RegionArchives::path(directory,0);
    const auto before=fs::file_size(file);
    CacheWrite short_record{{},4096,[](std::ostream &out){ return bool(out<<"short"); }};
    RegionArchives::Member wrong{2,&short_record};
    RegionArchives::save(directory,{&wrong,1});
    if (short_record.saved || fs::file_size(file)!=before || !verify()) return false;
    // Make a known member the last one, then alter only its checksum.
    RegionArchives::Member last{4,&records[4]};
    RegionArchives::save(directory,{&last,1});
    if (fs::file_size(file)!=before || !verify()) return false;
    {
        std::fstream f(file,std::ios::in|std::ios::out|std::ios::binary);
        f.seekp(-1,std::ios::end);
        f.put('!');
    }
    if (!verify(4) || RegionArchives::contains(directory,4)) return false;
    RegionArchives::save(directory,{&last,1});
    if (!verify() || !RegionArchives::contains(directory,4)) return false;
    // A successful lookup pins the original bytes even across a replacement.
    RegionArchives older;
    if (older.read(directory,0).empty()) return false;
    fs::resize_file(file,before-1);
    RegionArchives truncated;
    return truncated.read(directory,0).empty() && !older.read(directory,0).empty();
}

bool check_xref_cache_batch() {
    using namespace dfa::native;
    namespace fs = std::filesystem;
    const auto root = fs::temp_directory_path() /
        ("dfa-xref-batch-" + std::to_string(std::chrono::steady_clock::now().time_since_epoch().count()));
    if (!fs::create_directory(root)) return false;
    struct Cleanup {
        fs::path root;
        ~Cleanup() { std::error_code ec; fs::remove_all(root, ec); }
    } cleanup{root};
    auto path = [&](char c) { return root / (std::string(64, c) + ".qix"); };
    const auto keep = path('a'), replace = path('b'), broken = path('c'), victim = path('d');
    const auto filler = path('e'), inserted = path('f'), foreign = path('z');
    std::promise<void> other_key;
    auto independent = other_key.get_future();
    std::future<void> waiter;
    bool waits_for_owner;
    {
        XrefBuildLock owner(keep);
        waiter = std::async(std::launch::async, [&] {
            { XrefBuildLock unrelated(replace); }
            other_key.set_value();
            XrefBuildLock same(keep);
        });
        waits_for_owner = independent.wait_for(std::chrono::seconds(5)) == std::future_status::ready &&
                          waiter.wait_for(std::chrono::milliseconds(40)) == std::future_status::timeout;
    }
    waiter.get();
    if (!waits_for_owner) return false;
    {
        const auto folder=root/"independent";
        if (!fs::create_directory(folder)) return false;
        std::array<CacheWrite,12> burst{};
        for (std::size_t i=0;i<burst.size();++i) {
            const auto dst=folder/(std::string(64,"0123456789ab"[i])+".qix");
            const auto bytes=std::string(16,static_cast<char>('A'+i));
            burst[i]={dst,i==3 ? 15u : 16u,[dst,bytes,i](std::ostream &out) {
                out.write(bytes.data(),8);
                // While writing, the reader sees an older complete record
                // or no readable record. It never sees the partial bytes.
                std::ifstream reader(dst,std::ios::binary);
                if (reader && reader.get()!='X') return false;
                out.write(bytes.data()+8,8);
                return i!=1 && i!=2;
            }};
        }
        for (auto i:{0,1}) std::ofstream(burst[i].path,std::ios::binary)<<"X";
#ifdef _WIN32
        CacheRegionHints hints(folder);
        if (!hints.probe(burst[1].path) || hints.probe(burst[6].path)) return false;
#endif
        save_cache_batch(burst,folder/"keep.qix");
        for (std::size_t i=0;i<burst.size();++i) {
            const auto &job=burst[i];
            const bool ok=i==0 || i>=4;
            if (job.saved!=ok || fs::exists(job.path)!=(ok || i==1)) return false;
            if (!fs::exists(job.path)) continue;
            std::ifstream in(job.path,std::ios::binary);
            std::string payload;
            in>>payload;
            if (payload!=(ok ? std::string(16,static_cast<char>('A'+i)) : "X")) return false;
        }
#ifdef _WIN32
        if (!hints.probe(burst[6].path)) return false;
#endif
    }
    for (auto [p, n] : {std::pair{keep, 1}, {replace, 5}, {broken, 4}, {victim, 32}, {filler, 0}, {foreign, 99}})
        std::ofstream(p, std::ios::binary) << std::string(n, 'a');
    fs::resize_file(filler, xref_file_limit - 42);
    const auto before = fs::file_time_type::clock::now() - std::chrono::hours(2);
    fs::last_write_time(keep, before);
    fs::last_write_time(victim, before + std::chrono::minutes(1));
    std::array<CacheWrite, 3> files{{
        {replace, 6, [](std::ostream &out) { return bool(out << "123456"); }},
        {broken, 20, [](std::ostream &out) { out << "partial"; return false; }},
        {inserted, 31, [](std::ostream &out) { return bool(out << std::string(31, 'x')); }}
    }};
    {
        CacheLock lock(root);
        if (!lock.held) return false;
        save_cache_batch(files, keep);
        if (std::any_of(files.begin(), files.end(), [](const auto &f) { return f.saved; }) || fs::exists(inserted)) return false;
    }
    fs::create_directory(root / "writing"); // orphan left by an older release
    save_cache_batch(files, keep);
    auto partial = broken;
    partial += ".tmp";
    return files[0].saved && !files[1].saved && files[2].saved && !fs::exists(victim) && !fs::exists(partial) &&
           fs::file_size(keep) == 1 && fs::file_size(replace) == 6 && fs::file_size(broken) == 4 &&
           fs::file_size(inserted) == 31 && fs::file_size(filler) == xref_file_limit - 42 && fs::file_size(foreign) == 99;
}

namespace {
bool check_replay_ranges(const std::filesystem::path &path) {
    using namespace dfa::native::xref;
    constexpr unsigned base = 0xffed, n = 22000;
    std::vector<std::uint8_t> code(n * 7 + 16, 0x90);
    std::vector<Bucket> buckets(5);
    unsigned last_other = 0;
    for (unsigned i = 0; i < n; ++i) {
        const auto ip = base + 7 * i;
        const bool other = i == 1 || i % 31 == 30;
        const auto target = (other ? 0x40000 : 0x30000) + (i * 73) % 23;
        auto *p = code.data() + 7 * i;
        p[0] = i % 64 == 63 ? 0x90 : 0x48;
        p[1] = 0x8d;
        p[2] = 5;
        const auto disp = target - ip - 7;
        std::memcpy(p + 3, &disp, 4);
        // The first reference in the second region was reached after its REX
        // prefix. The broader sweep decodes the same operand one byte earlier.
        const auto source = ip + (i == 1 || p[0] == 0x90);
        if (other) last_other = source;
        buckets[target >> 16].push_back((std::uint64_t(target & 0xffff) << 35) | (std::uint64_t(source) << 3) | Address);
    }
    dfa::native::Image image(code);
    image.pe.image_size = 0x50000;
    const auto size = static_cast<unsigned>(code.size());
    image.pe.sections.push_back({".text", base, size, 0, size, 0x20000000});
    EncodedIndex original;
    original.stats.edges = n;
    if (!original.flush(buckets, n, true) || !original.save_directory(path)) return false;
    struct Remove { std::filesystem::path p; ~Remove() { std::error_code ec; std::filesystem::remove(p, ec); } } remove{path};
    dfa::MappedFile mapped(path);
    const auto directory = EncodedIndex::checked_directory(mapped.bytes());
    auto replay = std::make_unique<SourceReplay>();
    EncodedIndex::prepare_replay(directory, *replay);
    std::uint64_t work = 0;
    Bucket candidates;
    if (replay->collect(image, base, base, 3, n, candidates, work) ||
        replay->collect(image, last_other, last_other, 4, n, candidates, work) || work) return false;
    if (!EncodedIndex::recover_region(directory, image, 3, work, replay.get())) return false;
    if (!replay->collect(image, base + 8, last_other, 4, n, candidates, work) ||
        candidates.size() != n / 31) return false;
    for (unsigned region : {3u, 4u}) {
        const auto recovered = EncodedIndex::recover_region(directory, image, region, work, replay.get());
        if (!recovered) return false;
        for (unsigned offset : {0u, 4u, 22u, 23u}) {
            const auto target = (region << 16) | offset;
            const auto a = original.find(target, 8, 11), b = recovered->find(target, 8, 11);
            if (a.limited != b.limited || a.scope != b.scope || a.lines.size() != b.lines.size()) return false;
            for (unsigned i = 0; i < a.lines.size(); ++i)
                if (a.lines[i].rva != b.lines[i].rva || a.lines[i].text != b.lines[i].text) return false;
        }
    }
    return true;
}
}

bool check_xref_recovery() {
    using namespace dfa::native::xref;
    constexpr std::uint32_t target = 0x30080, base = 0x1000;
    std::vector<std::uint8_t> code;
    std::vector<Bucket> buckets(4);
    auto reference = [&](std::uint32_t source, Kind kind) {
        buckets[3].push_back((std::uint64_t(target & bucket_mask) << 35) | (std::uint64_t(source) << 3) | kind);
    };
    auto operand = [&](std::initializer_list<std::uint8_t> op, std::uint32_t dest) {
        const auto ip = base + static_cast<std::uint32_t>(code.size());
        code.insert(code.end(), op);
        const auto end = code.size() + 4;
        const auto disp = dest - (base + static_cast<std::uint32_t>(end));
        code.resize(end);
        std::memcpy(code.data() + end - 4, &disp, 4);
        return ip;
    };
    const auto first = operand({0x48, 0x8d, 5}, target);
    reference(first, Address);
    const auto decoy = operand({0x48, 0x8d, 5}, target + 0x10000);
    const auto replace = operand({0x48, 0x8d, 5}, target);
    reference(replace, Address);
    for (unsigned i = 0; i < 12; ++i) reference(operand({0x66, 0x8b, 5}, target), Memory);
    for (std::uint8_t op : {0x8d, 0x8b, 0x89}) {
        for (unsigned i = 0; i < 9; ++i) {
            const auto rex = static_cast<std::uint8_t>(0x40 | i);
            const auto modrm = static_cast<std::uint8_t>(5 | ((i % 8) << 3));
            reference(operand({rex, op, modrm}, target), op == 0x8d ? Address : Memory);
        }
    }
    const auto slot = operand({0xff, 0x15}, target);
    reference(slot, Memory);
    reference(slot, IndirectCall);
    code.push_back(0xc3);

    dfa::native::Image image(code);
    image.pe.image_size = 0x50000;
    const auto size = static_cast<std::uint32_t>(code.size());
    image.pe.sections.push_back({".text", base, size, 0, size, 0x20000000});
    EncodedIndex original;
    original.stats.edges = buckets[3].size();
    if (!original.flush(buckets, static_cast<std::uint32_t>(original.stats.edges), true)) return false;
    const auto folder = std::filesystem::temp_directory_path() /
        ("dfa-xref-recovery-" + std::to_string(std::chrono::steady_clock::now().time_since_epoch().count()));
    if (!std::filesystem::create_directory(folder)) return false;
    const auto path = folder / "directory.qix";
    struct Cleanup {
        std::filesystem::path file;
        ~Cleanup() {
            std::error_code ec;
            std::filesystem::remove(file, ec);
            std::filesystem::remove(file.parent_path(), ec);
        }
    } cleanup{path};
    if (!original.save_directory(path)) return false;
    dfa::MappedFile mapped(path);
    const auto directory = EncodedIndex::checked_directory(mapped.bytes());
    std::uint64_t work = 0;
    const auto recovered = EncodedIndex::recover_region(directory, image, 3, work);
    if (!recovered || !work) return false;
    const auto exact = original.find(target, 100, 0), actual = recovered->find(target, 100, 0);
    if (actual.lines.size() != exact.lines.size() || actual.scope != exact.scope || actual.limited) return false;
    for (std::size_t i = 0; i < exact.lines.size(); ++i)
        if (actual.lines[i].rva != exact.lines[i].rva || actual.lines[i].text != exact.lines[i].text) return false;
    for (std::size_t budget : {std::size_t{0}, std::size_t{128u << 20}}) {
        auto replay = std::make_unique<SourceReplay>(budget);
        EncodedIndex::prepare_replay(directory, *replay);
        Bucket direct;
        if (replay->collect(image, first, slot, 3, 100, direct, work) ||
            !replay->collect(image, first, slot, 3, 100, direct, work) || direct.size() + 1 != exact.lines.size()) return false;
        const auto verified = EncodedIndex::recover_region(directory, image, 3, work, replay.get());
        if (!verified) return false;
        const auto page = verified->find(target, 100, 0);
        if (page.scope != exact.scope || page.lines.size() != exact.lines.size()) return false;
        for (std::size_t i = 0; i < page.lines.size(); ++i)
            if (page.lines[i].rva != exact.lines[i].rva || page.lines[i].text != exact.lines[i].text) return false;
    }
    // Equal counts with a different source, or a different operand kind, must
    // never pass verification. Keep the supplied directory identical each time.
    code[decoy - base + 5] -= 1;
    code[replace - base + 5] += 1;
    if (EncodedIndex::recover_region(directory, image, 3, work)) return false;
    code[decoy - base + 5] += 1;
    code[replace - base + 5] -= 1;
    code[first - base + 1] = 0x8b;
    return !EncodedIndex::recover_region(directory, image, 3, work) && check_replay_ranges(folder / "overlap.qix");
}

bool check_xref_offsets() {
    using namespace dfa::native::xref;
    for (unsigned shift : {0u, 8u, 16u, 19u}) {
        for (bool linear : {false, true}) {
            std::vector<Bucket> buckets(1);
            EncodedIndex index;
            std::vector<std::uint32_t> targets, sources;
            std::uint32_t target = 0x100;
            for (unsigned i = 0; i < 300; ++i) {
                // The variable gaps include one three-byte gap in a full
                // group and two-byte gaps in the final short group.
                auto gap = linear ? 5u : 3u;
                if (!linear && i % 11 == 1) gap = 149;
                if (!linear && i == 71) gap = 17000;
                target += gap;
                const auto source = 0x70000000u + (((i * 139) & 255u) << shift);
                buckets[0].push_back((std::uint64_t(target) << 35) | (std::uint64_t(source) << 3) | 3);
                targets.push_back(target);
                sources.push_back(source);
            }
            index.stats.edges = targets.size();
            if (!index.flush(buckets, static_cast<std::uint32_t>(targets.size()), true)) return false;
            for (std::size_t i = 0; i < targets.size(); ++i) {
                const auto answer = index.find(targets[i], 2, 0);
                const auto before = index.find(targets[i]-1, 1, 0, Detail::Silent);
                if (answer.limited || answer.lines.size() != 1 || answer.lines[0].rva != sources[i] ||
                    answer.lines[0].text != "address" || answer.xref_gap_end ||
                    !before.lines.empty() || before.xref_gap_end!=targets[i] || !before.scope.empty())
                    return false;
            }
        }
    }
    // Non-byte widths cross different word boundaries. A late non-divisible
    // source invalidates the sampled stride even though the minimum and
    // maximum still lie on it.
    for (unsigned bits : {3u, 7u, 9u, 13u, 17u, 20u, 23u, 27u, 31u}) {
        const auto maximum = (std::uint32_t{1} << bits) - 1;
        const auto scale = bits > 29 ? 1u : 7u;
        const auto low = UINT32_MAX - maximum * scale;
        for (bool outlier : {false, true}) {
            std::mt19937 random(bits);
            std::vector<Bucket> buckets(1);
            EncodedIndex index;
            std::array<std::uint32_t, 253> sources;
            for (unsigned i = 0; i < sources.size(); ++i) {
                auto value = static_cast<std::uint32_t>(random()) & maximum;
                if (i < 2) value = i ? maximum : 0;
                sources[i] = low + value * scale;
                if (outlier && i == 241) sources[i] = low + 1;
                buckets[0].push_back((std::uint64_t(4 * i) << 35) | (std::uint64_t(sources[i]) << 3) | 4);
            }
            index.stats.edges = sources.size();
            if (!index.flush(buckets, static_cast<std::uint32_t>(sources.size()), true)) return false;
            for (unsigned i = 0; i < sources.size(); ++i) {
                const auto answer = index.find(4 * i, 1, 0);
                if (answer.limited || answer.lines.size() != 1 || answer.lines[0].rva != sources[i] ||
                    answer.lines[0].text != "memory") return false;
            }
        }
    }
    return true;
}

bool check_xref_pages() {
    using namespace dfa::native::xref;
    constexpr std::array labels{"call", "jump", "branch"};
    std::mt19937 random(41);
    for (unsigned runs : {2u, 3u, 7u, 19u}) {
        EncodedIndex index;
        std::vector<Bucket> buckets(1);
        std::array<Bucket, 3> expected;
        for (unsigned run = 0; run < runs; ++run) {
            const std::uint32_t count = run % 5 == 0 ? 17 : 991 + random() % 2000;
            for (std::uint32_t i = 0; i < count; ++i) {
                const unsigned target = random() % expected.size();
                // Include identical keys across runs, interleaved high RVAs,
                // and disjoint source ranges with several kinds per address.
                std::uint32_t source = 17;
                unsigned kind = 0;
                if (target) {
                    source = target == 1 ? UINT32_MAX - random() % 4096 : run * 4096 + random() % 1024;
                    kind = random() % labels.size();
                }
                const auto key = (std::uint64_t(source) << 3) | kind;
                expected[target].push_back(key);
                buckets[0].push_back((std::uint64_t(0x800 + target) << 35) | key);
            }
            index.stats.edges += count;
            if (!index.flush(buckets, count, run + 1 == runs)) return false;
        }
        if (index.find(0x700, 1, 0).xref_gap_end!=0x800 || index.find(0x803, 1, 0).xref_gap_end!=0x10000)
            return false;
        for (unsigned target = 0; target < expected.size(); ++target) {
            auto &keys = expected[target];
            std::sort(keys.begin(), keys.end());
            Bucket calls;
            for (auto key:keys) if ((key&7)==Call) calls.push_back(key);
            const auto call_count=static_cast<std::uint32_t>(calls.size());
            for (auto skip:std::array{0u,1u,call_count/2,call_count,UINT32_MAX}) {
                const auto answer=index.find(0x800+target,3,skip,Detail::Silent,Selection::DirectCalls);
                const auto count=std::min(3u,call_count-std::min(skip,call_count));
                if (answer.lines.size()!=count || answer.limited!=(std::uint64_t(skip)+count<call_count))
                    return false;
                for (unsigned i=0;i<count;++i)
                    if (answer.lines[i].rva!=(calls[skip+i]>>3) || answer.lines[i].text!="call") return false;
            }
            const auto size = static_cast<std::uint32_t>(keys.size());
            std::vector<std::uint32_t> skips{0, 1, 254, 255, 256, 257, size / 2, size - 1, size, UINT32_MAX};
            for (unsigned i = 0; i < 64; ++i) skips.push_back(random() % size);
            for (auto skip : skips) {
                const auto limit = 1u + random() % 35;
                const auto answer = index.find(0x800 + target, limit, skip);
                const auto count = std::min<std::uint32_t>(limit, size - std::min(skip, size));
                if (answer.xref_gap_end || answer.lines.size() != count || answer.limited != (std::uint64_t(skip) + count < size))
                    return false;
                for (std::uint32_t i = 0; i < count; ++i) {
                    const auto key = keys[skip + i];
                    if (answer.lines[i].rva != (key >> 3) || answer.lines[i].text != labels[key & 7]) return false;
                }
            }
        }
    }
    return true;
}
