#pragma once
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace dfa::native {
struct Image;

class DebugTypes {
public:
    struct Variable { std::string type,name; };
    struct Member {
        std::string record;
        std::uint32_t offset;
        Variable field;
        std::uint32_t record_bytes=0;
        // Nonzero for a contiguous fixed array. The field's type then
        // describes one element, and offset addresses its first element.
        std::uint32_t array_count=0;
        // Opaque identity of the union itself, never an active member.
        std::uint64_t union_id=0;
    };
    // A local and a zero-based parameter occupy the same physical register
    // throughout [begin,end). Only a fully covered instruction can use it.
    struct Alias {
        std::string local,record;
        std::uint32_t argument,begin,end;
        std::string reg;
    };
    struct Function {
        std::uint32_t entry;
        Variable result;
        std::vector<Variable> parameters;
        std::vector<Member> members;
        std::vector<Alias> aliases;
        // A present but empty linkage name means that the declarations
        // cannot establish identity. Never fall back to the short name.
        std::optional<std::string> linkage;
    };
    explicit DebugTypes(const Image &image);
    ~DebugTypes();
    std::optional<Function> lookup(const Image &image,std::uint32_t entry);
    std::string alternatives(std::uint64_t id,unsigned within,unsigned bits) const;
    struct Choices {
        std::string names;
        bool add(std::string_view path) {
            if (path.empty() || names.find('|')!=names.npos || names==path ||
                names.size()+!names.empty()+path.size()>32) return false;
            if (!names.empty()) names+='|';
            names+=path;
            return true;
        }
    };

private:
    struct State;
    std::unique_ptr<State> state;
};
} // namespace dfa::native
