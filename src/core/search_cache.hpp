#pragma once
#include <cstddef>
#include <list>
#include <map>

namespace dfa::search_detail {
// One session, one input. Each entry owns a charged allocation (or one
// fixed-size proof slot). A clipped read can require a larger allocation
// at the same offset later. Remove the old charge before admitting it.
template<class Value>
class SearchCache {
    using Order=std::list<std::size_t>;
    struct Entry {
        Order::iterator recent;
        std::size_t cost;
        Value value{};
        Entry(Order::iterator position,std::size_t charge):recent(position),cost(charge) {}
    };
    Order order_;
    std::map<std::size_t,Entry> items_;
    std::size_t total_=0;
public:
    SearchCache()=default;
    SearchCache(const SearchCache &)=delete;
    SearchCache &operator=(const SearchCache &)=delete;

    Value *find(std::size_t offset) {
        const auto it=items_.find(offset);
        if (it==items_.end()) return nullptr;
        order_.splice(order_.begin(),order_,it->second.recent);
        return &it->second.value;
    }
    void erase(std::size_t offset) {
        const auto it=items_.find(offset);
        if (it==items_.end()) return;
        order_.erase(it->second.recent);
        total_-=it->second.cost;
        items_.erase(it);
    }
    Value *replace(std::size_t offset,std::size_t cost,std::size_t budget,std::size_t count) {
        if (!cost || cost>budget || !count) return nullptr;
        erase(offset);
        while (total_>budget-cost || items_.size()>=count) erase(order_.back());
        order_.push_front(offset);
        try {
            auto &item=items_.try_emplace(offset,order_.begin(),cost).first->second;
            total_+=cost;
            return &item.value;
        } catch (...) {
            order_.pop_front();
            throw;
        }
    }
    void clear() {
        items_.clear();
        order_.clear();
        total_=0;
    }
};
} // namespace dfa::search_detail
