#pragma once
#include <stop_token>

namespace dfa::native::xref {
// A session can have an independent foreground lookup while an index builds.
// Keep the stop signal and any missing-evidence notice local to the request,
// including nested queries. Workers receive an explicit token from their owner.
struct Cancelled {};
class Request {
    static inline thread_local Request *active_{};
    Request *prior_;
    std::stop_token stop_;
    bool pending_,wait_;
public:
    bool pending_entries=false;

    explicit Request(const std::stop_token &stop,bool pending=false,bool wait=true)
        : prior_(active_),stop_(stop),pending_(pending),wait_(wait) { active_=this; }
    Request(const Request &)=delete;
    Request &operator=(const Request &)=delete;
    ~Request() { active_=prior_; }
    static std::stop_token token() { return active_ ? active_->stop_ : std::stop_token{}; }
    static bool pending() { return active_ && active_->pending_; }
    static bool may_wait() { return !pending() || active_->wait_; }
    static bool stopped() noexcept { return active_ && active_->stop_.stop_requested(); }
    static void check() { if (stopped()) throw Cancelled{}; }
    static void entries_pending() { if (active_) active_->pending_entries=true; }
};
} // namespace dfa::native::xref
