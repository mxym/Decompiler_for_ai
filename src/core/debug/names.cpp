#include "names.hpp"
#include "../native_image.hpp"
#include "dfa/utf8.hpp"
#include <algorithm>

namespace dfa::native::debug {
bool Names::add(const Image &image,std::uint32_t at,bool function,std::string_view text) {
    if (text.empty() || text.size()>NameBudget::spelling || !valid_utf8(text) ||
        std::ranges::any_of(text,[](unsigned char c){return c<32 || c==127;}) ||
        text.find("*/")!=text.npos || text.find("/*")!=text.npos) return true;
    if (image.at(at,function).empty()) return true;
    if (rows.size()>=NameBudget::entries || text.size()>NameBudget::text-bytes) {
        partial=true;
        return false;
    }
    rows.push_back({at,function,std::string(text)});
    bytes+=static_cast<unsigned>(text.size());
    return true;
}
void Names::finish() {
    std::sort(rows.begin(),rows.end(),[](const Name &a,const Name &b) {
        if (a.at!=b.at) return a.at<b.at;
        if (a.function!=b.function) return a.function>b.function;
        return a.text<b.text;
    });
    rows.erase(std::unique(rows.begin(),rows.end(),[](const Name &a,const Name &b){
        return a.at==b.at && a.function==b.function && a.text==b.text;
    }),rows.end());
}
std::string_view Names::exact(std::uint32_t at,bool function) const {
    const auto pos=std::ranges::lower_bound(rows,at,{},&Name::at);
    if (pos==rows.end() || pos->at!=at || pos->function!=function) return {};
    if (pos+1!=rows.end() && pos[1].at==at) return {};
    return pos->text;
}
std::optional<std::uint32_t> Names::resolve(std::string_view name) const {
    if (partial || name.empty()) return {};
    std::optional<std::uint32_t> found;
    for (const auto &row:rows) if (row.text==name) {
        if (found && *found!=row.at) return {};
        found=row.at;
    }
    return found;
}
const Names &names(const Image &image) {
    std::call_once(image.debug_names_once,[&] {
        auto &out=image.debug_names;
        if (image.legacy_text || image.dump || image.is_macho()) return;
        if (const auto *pdb=image.local_pdb();pdb && pdb->available()) pdb->names(image,out);
        DebugTypes::names(image,out);
        out.finish();
    });
    return image.debug_names;
}
std::string label(const Image &image,std::uint32_t target,bool function,std::size_t limit) {
    if (image.legacy_text) return {};
    const auto &table=names(image);
    const auto raw=table.exact(target,function);
    return raw.size()<=limit ? std::string(raw) : std::string{};
}
}
