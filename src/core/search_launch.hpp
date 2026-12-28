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
    bool ready(std::size_t done,std::size_t left) const {
        const std::chrono::duration<double,std::milli> duration=Clock::now()-started;
        return useful(duration.count(),done,left);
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
