#pragma once
#include <algorithm>
#include <chrono>
#include <cstddef>

namespace dfa::search_detail {
// An asynchronous driver open still has to finish when a short-lived
// command exits. Let the host's observed rate predict whether there will
// be another batch after the cold start. A ready device bypasses this.
class SearchLaunch {
    using Clock=std::chrono::steady_clock;
    Clock::time_point started=Clock::now();
    std::size_t consumed=0,remaining=0;
public:
    explicit SearchLaunch(std::size_t length=0) : remaining(length) {}
    static constexpr bool useful(double elapsed_ms,std::size_t done,std::size_t left) {
        // A fresh Windows OpenCL process took ~220 ms even with warm kernels.
        constexpr double startup_ms=200.0;
        return done && left && elapsed_ms*static_cast<double>(left)>startup_ms*static_cast<double>(done);
    }
    static constexpr bool profitable(double host_ms,std::size_t done,std::size_t left) {
        // The driver, compilation, staging and transfers all belong to this
        // command. A small first window can include file-open and page-fault
        // costs, so sample a full host wave before extrapolating. Do not
        // start OpenCL on the last 2 GiB or on a faster CPU search.
        if (done<(64u<<20) || left<(std::size_t{2}<<30) || !useful(host_ms,done,left)) return false;
        constexpr double startup_ms=350.0;
        constexpr double transferred_per_ms=2.5*(1u<<30)/1000.0;
        const auto projected=host_ms*static_cast<double>(left)/static_cast<double>(done);
        return projected>startup_ms+static_cast<double>(left)/transferred_per_ms;
    }
    bool ready(std::size_t done,std::size_t left) const {
        const std::chrono::duration<double,std::milli> duration=Clock::now()-started;
        return profitable(duration.count(),done,left);
    }
    void skip(std::size_t count) { remaining-=std::min(count,remaining); }
    bool offer(std::size_t count,std::size_t minimum) {
        const auto done=consumed;
        count=std::min(remaining,count);
        consumed+=count;
        remaining-=count;
        if (!done) started=Clock::now();
        return done>=minimum && remaining && ready(done,remaining);
    }
};
} // namespace dfa::search_detail
