#pragma once
#include "native_function.hpp"
#include "native_project.hpp"
#include <map>

namespace dfa::native::display {
// The scheduler may reorder blocks, remove jumps or duplicate a join.
// Assign each physical interval to its first surviving anchor, once per
// whole view. A page must not steal a note belonging to a previous page.
class NoteOwners {
    std::map<std::uint32_t,std::size_t> rows;
public:
    template<class Row>
    NoteOwners(const Project *notes,std::size_t size,Row row) {
        if (notes) for (std::size_t i=0;i<size;++i) rows.try_emplace(row(i).rva,i);
    }
    void append(const Project &notes,const FunctionCode &code,NativeLine &line,
                std::uint32_t ip,std::size_t index) const {
        line.comments_rendered=true;
        const auto pos=rows.find(ip);
        if (pos==rows.end() || pos->second!=index) return;
        const auto next=std::next(pos);
        notes.append_comments(line,code,ip,pos==rows.begin() ? code.ops.begin()->first : ip,
            next==rows.end() ? std::uint64_t(code.ops.rbegin()->first)+1 : next->first);
    }
};

// Bound a wire record to 16 physical rows or roughly 1 KiB between
// statements. Never split an expression, its notes or its source set.
inline bool new_block(std::string_view text,const BodyRow &row,std::size_t count,bool compact) {
    constexpr std::size_t max_rows=16,soft_bytes=1024;
    return count>=max_rows || text.size()>=soft_bytes || row.kind==BodyRowKind::SwitchPage ||
           (compact && row.compact_label) ||
           (row.kind==BodyRowKind::Text && (row.text.starts_with("case ") || row.text.starts_with("default:") ||
                                           (!compact && row.text.starts_with('L') && row.text.ends_with(':'))));
}
} // namespace dfa::native::display
