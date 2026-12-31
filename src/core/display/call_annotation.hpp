#pragma once
#include <array>
#include <cstdint>
#include <string>
#include <string_view>

namespace dfa::native::display {
// This dictionary is local to a single output string, never to a session.
// Use the PageCalls bucket count. A collision, changed slot or spelling
// simply prints the complete name.
struct ImportAnnotations {
    struct Entry {
        std::uint32_t target=0;
        std::size_t at=0,length=0;
    };
    std::array<Entry,32> entries{};

    void append(std::string &out,std::string_view text,std::uint32_t target) {
        const auto mark=text.rfind("); /* ");
        if (mark!=text.npos && text.starts_with("call(image+0x")) {
            const auto close=text.find(" */",mark+6);
            if (close!=text.npos) {
                const auto name=text.substr(mark+6,close-mark-6);
                if ((name.starts_with("got:") || name.find('!')!=name.npos) &&
                    name.find_first_of(" \t\n*/")==name.npos) {
                    auto &prev=entries[(target>>3)%entries.size()];
                    if (prev.length==name.size() && prev.target==target &&
                        std::string_view(out).substr(prev.at,prev.length)==name) {
                        out+=text.substr(0,mark+2);
                        out+=text.substr(close+3);
                        return;
                    }
                    prev={target,out.size()+mark+6,name.size()};
                }
            }
        }
        out+=text;
    }
};
} // namespace dfa::native::display
