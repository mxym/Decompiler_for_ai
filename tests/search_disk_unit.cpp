#include "search_disk_win.hpp"
#include "search_blocks.hpp"
#include "session_search.hpp"
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
constexpr std::size_t block = 256 * 1024, fixture_chunk = 1024 * 1024;

void require(bool value, const char *why) {
    if (!value)
        throw std::runtime_error(why);
}

template <std::size_t step = fixture_chunk>
void check(const std::filesystem::path &path, const std::vector<std::uint8_t> &data, std::size_t ahead,
           std::size_t context, bool early, bool locked, std::size_t start = 0, std::size_t finish = SIZE_MAX,
           HANDLE original = INVALID_HANDLE_VALUE) {
    finish = std::min(finish, data.size());
    std::size_t checked = start, resume = start;
    auto window = [&](std::span<const std::uint8_t> bytes, std::size_t base, std::size_t first, std::size_t last) {
        require(base + first == checked && base + last <= finish && first <= last,
                "discontinuous search interval");
        require(base <= checked - std::min(checked, context), "missing left context");
        require(bytes.size() - last >= std::min(ahead, finish - (base + last)), "missing lookahead");
        require(base + bytes.size() <= finish && std::equal(bytes.begin(), bytes.end(), data.data() + base),
                "read-ahead buffer contents differ from source");
        checked = base + last;
        return early && checked > start;
    };
    const auto ok = dfa::search_detail::scan_large_disk_file<block, step>(path, data.size(), ahead, context, resume,
                                                                         window, finish, original);
    if (locked) {
        require(!ok && resume == checked && resume > 0 && resume <= 5 * fixture_chunk,
                "invalid restart position after I/O failure");
    } else {
        require(ok && (early ? checked > start && checked < finish : checked == finish), "incomplete traversal");
    }
}
void check_extents(const std::filesystem::path &path,const std::vector<std::uint8_t> &data,
                   bool early,bool locked,std::size_t finish) {
    constexpr std::size_t origin=117, ahead=191;
    const dfa::MappedFile::Ranges ranges{
        {13,2*fixture_chunk-211},{3*fixture_chunk+15,3*fixture_chunk+817},
        {5*fixture_chunk+91,5*fixture_chunk+210},{7*fixture_chunk,16*fixture_chunk-1},
        {finish-origin-300,finish-origin}};
    std::size_t index=0,visits=0,resume=origin+103,checked=resume;
    auto visit=[&](std::span<const std::uint8_t> bytes,std::size_t base,std::size_t first,std::size_t last) {
        require(index<ranges.size(),"unexpected extent");
        const auto interval=ranges[index];
        require(base+first==std::max(checked,origin+interval.first) && first<last &&
                base+last<=origin+interval.second,"misordered extent");
        require(bytes.size()-last==std::min(ahead,finish-base-last) &&
                std::equal(bytes.begin(),bytes.end(),data.data()+base),"bad aligned range or lookahead");
        checked=base+last;
        if (checked==origin+interval.second) ++index;
        ++visits;
        return early;
    };
    const auto ok=dfa::search_detail::scan_large_disk_file<block,fixture_chunk>(
        path,data.size(),ahead,0,resume,visit,finish,INVALID_HANDLE_VALUE,ranges,origin);
    if (locked) require(!ok && resume==checked && visits>0 && checked<5*fixture_chunk,
                        "lost restart after a failed filtered read");
    else require(ok && (early ? visits==1 : index==ranges.size() && resume==finish),
                 "incorrect extent delivery or cancellation");
}
} // namespace

int main(int argc, char **argv) {
    try {
        require(argc == 2, "expected test directory");
        const auto path = std::filesystem::path(argv[1]) / "queue.bin";
        std::filesystem::create_directories(path.parent_path());
        std::vector<std::uint8_t> data(19 * fixture_chunk + 29);
        std::uint32_t rng = 21;
        for (auto &v : data) {
            rng = rng * 1664525 + 1013904223;
            v = static_cast<std::uint8_t>(rng >> 24);
        }
        const auto word = std::string(152, 'p') + " disk receipt";
        const std::array positions{fixture_chunk + 534193, 4 * fixture_chunk - 9, 12 * fixture_chunk + 7};
        for (const auto at : positions)
            for (std::size_t i = 0; i < word.size(); ++i) {
                data[at + 2*i] = static_cast<std::uint8_t>(word[i]);
                data[at + 2*i + 1] = 0;
            }
        {
            std::ofstream out(path, std::ios::binary);
            out.write(reinterpret_cast<const char *>(data.data()), static_cast<std::streamsize>(data.size()));
            out.close();
            require(bool(out), "could not write fixture");
        }
        const auto attributes = GetFileAttributesW(path.c_str());
        require(attributes != INVALID_FILE_ATTRIBUTES, "could not inspect fixture");
        const auto volume = std::filesystem::absolute(path).root_path();
        if (GetDriveTypeW(volume.c_str()) != DRIVE_FIXED ||
            (attributes & (FILE_ATTRIBUTE_COMPRESSED | FILE_ATTRIBUTE_ENCRYPTED | FILE_ATTRIBUTE_SPARSE_FILE |
                           FILE_ATTRIBUTE_REPARSE_POINT | FILE_ATTRIBUTE_OFFLINE))) {
            std::cout << "SKIP: fixture requires a local fixed volume with ordinary files\n";
            return 0;
        }
        check(path, data, 51, 48, false, false);
        check(path, data, fixture_chunk, fixture_chunk, false, false);
        check(path, data, 23, 12, true, false);
        check<4 * fixture_chunk>(path, data, 127, 19, false, false);
        check<4 * fixture_chunk>(path, data, fixture_chunk, 0, true, false);
        check_extents(path,data,false,false,data.size());
        check_extents(path,data,false,false,data.size()-9853);
        check_extents(path,data,true,false,data.size());

        // Exercise the same direct-I/O consumer used above physical RAM.
        // The first GPU prefix ends before the first match in its disk buffer.
        {
            dfa::MappedFile source(path);
            require(source.valid(), "could not map session fixture");
            for (auto gpu : {dfa::GpuMode::Off, dfa::GpuMode::Auto}) for (bool indexed:{false,true}) {
                dfa::search_detail::BlockIndex index({},source.size(),{},0);
                dfa::SessionSearch search(gpu, false);
                search.select_range(source.bytes(),0,&source,indexed ? &index : nullptr,dfa::SessionSearch::ReadMode::Disk);
                if (indexed) {
                    const auto empty=search.query("an absent label to populate the disk masks",1,false);
                    require(empty.error.empty() && empty.hits.empty() && !empty.limited,"unexpected literal match");
                    search.select_range(source.bytes().subspan(111),111,&source,&index,dfa::SessionSearch::ReadMode::Disk);
                }
                bool resume = false;
                for (auto at : positions) {
                    const auto page = search.query(word, 1, resume);
                    require(page.error.empty() && page.limited && page.hits.size() == 1 &&
                            page.hits.front().offset == at && page.hits.front().encoding == "utf16le",
                            "lost or reordered a match in a delivered disk window");
                    resume = true;
                }
                const auto end = search.query(word, 1, true);
                require(end.error.empty() && !end.limited && end.hits.empty(), "disk session did not finish");
            }
        }
        const auto handle =
            CreateFileW(path.c_str(), GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, nullptr,
                        OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, nullptr);
        require(handle != INVALID_HANDLE_VALUE, "could not open fixture for locking");
        check(path, data, 255, 0, false, false, 2 * fixture_chunk - 3, 5 * fixture_chunk + 17, handle);
        check(path, data, fixture_chunk, fixture_chunk, false, false, 2 * fixture_chunk + 7, 5 * fixture_chunk - 1,
              handle);
        check(path, data, 22, 0, true, false, 2 * fixture_chunk + 33, 6 * fixture_chunk, handle);
        check<4 * fixture_chunk>(path, data, 513, 0, false, false, 4 * fixture_chunk + 37,
                                 12 * fixture_chunk + 11, handle);
        OVERLAPPED range{};
        range.Offset = 5 * fixture_chunk;
        require(LockFileEx(handle, LOCKFILE_EXCLUSIVE_LOCK | LOCKFILE_FAIL_IMMEDIATELY, 0, fixture_chunk, 0, &range) != FALSE,
                "lock failed");
        check(path, data, 51, 48, false, true);
        check_extents(path,data,false,true,data.size());
        check(path, data, 51, 0, false, true, 2 * fixture_chunk + 3, data.size(), handle);
        check<4 * fixture_chunk>(path, data, 51, 0, false, true, 2 * fixture_chunk + 3, data.size(), handle);
        CloseHandle(handle);
        // Force the buffered policy even on machines with enough RAM to
        // map this entire fixture. Stop during prefetch, resume across a
        // seam, and then reuse the learned masks for a different word.
        {
            constexpr auto tile=16*fixture_chunk;
            constexpr std::size_t start=113;
            const std::string text="approved invoice";
            const std::array places{start+tile+43,start+3*tile-4,start+4*tile+11};
            const std::string label="\xe8\xb4\xa6\xe7\x9b\xae";
            const std::string wide="\x26\x8d\xee\x76";
            const std::array labels{start+2*tile-1,start+3*tile+71,start+4*tile+198};
            {
                std::ofstream stream(path,std::ios::binary|std::ios::in);
                const std::string dots(fixture_chunk,'.');
                stream.seekp(0,std::ios::end);
                for (int i=0;i<46;++i) stream.write(dots.data(),dots.size());
                for (auto pos:places) {
                    stream.seekp(pos);
                    stream.write(text.data(),text.size());
                }
                stream.seekp(start-2);
                stream.write(label.data(),label.size());
                std::copy(label.begin(),label.end(),data.begin()+start-2);
                for (auto pos:labels) {
                    const auto &word=pos==labels[1] ? wide : label;
                    stream.seekp(pos);
                    stream.write(word.data(),word.size());
                }
                require(stream.good(),"cannot extend the buffered fixture");
            }
            dfa::MappedFile source(path);
            require(source.valid(),"cannot map the buffered fixture");
            dfa::search_detail::BlockIndex index({},source.size(),{},0);
            dfa::SessionSearch search(dfa::GpuMode::Off,false);
            search.select_range(source.bytes().subspan(start),start,&source,&index,dfa::SessionSearch::ReadMode::Buffered);
            for (auto pos:places) {
                const auto page=search.query(text,1,pos!=places.front());
                require(page.error.empty() && page.hits.size()==1 && page.hits[0].offset==pos,
                        "lost a hit during buffered prefetch");
            }
            const auto tail=search.query(text,1,true);
            require(tail.error.empty() && tail.hits.empty() && !tail.limited,"unexpected trailing hit");
            const auto changed=search.query("invoice",1,false);
            require(changed.error.empty() && changed.hits.size()==1 && changed.hits.front().offset==places[0]+9,
                    "learned filter lost an earlier buffered tile");
            // Let a complete miss read the unaligned stream first. Narrow and wide
            // starts can belong to a block spanning two consecutive input buffers.
            dfa::search_detail::BlockIndex fresh({},source.size(),{},0);
            dfa::SessionSearch names(dfa::GpuMode::Off,false);
            names.select_range(source.bytes().subspan(start),start,&source,&fresh,dfa::SessionSearch::ReadMode::Buffered);
            const auto empty=names.query(label+"-missing",1,false);
            require(empty.error.empty() && empty.hits.empty() && !empty.limited,"unexpected buffered label");
            for (auto pos:labels) {
                const auto result=names.query(label,1,pos!=labels[0]);
                require(result.error.empty() && result.hits.size()==1 && result.hits.front().offset==pos &&
                        result.hits.front().encoding==(pos==labels[1] ? "utf16le" : "utf8"),
                        "lost a label spanning a buffered seam");
            }
            names.select_range(source.bytes(),0,&source,&fresh,dfa::SessionSearch::ReadMode::Buffered);
            const auto outer=names.query(label,1,false);
            require(outer.error.empty() && outer.hits.size()==1 && outer.hits.front().offset==start-2,
                    "a clipped first block cannot exclude a match in a larger range");
        }
        data.resize(3 * fixture_chunk);
        std::filesystem::resize_file(path, data.size());
        check(path, data, 0, 0, false, false);
        std::cout << "PASS\n";
        return 0;
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
